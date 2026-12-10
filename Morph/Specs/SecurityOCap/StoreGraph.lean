/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.StoreEval
import Morph.Specs.SecurityOCap.Spec

namespace Morph.Specs.SecurityOCap

open Morph (Memory Block)

/-!
# The store as an access graph (ADR-041 step 2)

The OCap spec's `AccessGraph` instantiated over the store authority:

* **nodes** = the root (the context's capability) plus one node per listed
  block;
* **edges** = one root edge per *allocated* block (authority is minted only
  by allocation and attenuated by casts, ADR-042);
* `Allowed` at the root is therefore exactly the store's allocation
  predicate, and (via `getBlock?`) exactly the rights predicate on a
  resolved block.
-/

/-- The root node: the context's capability. -/
def storeRoot : Node := Node.mk "ctx"

/-- A block id as a node (a unary string: injective by length, and
disjoint from the root's mixed alphabet). -/
def blockNode (id : Morph.Core.BlockId) : Node :=
  Node.mk (String.ofList (List.replicate id.id 'x'))

/-- The access graph of a store: the root plus every listed block as a
node, and one root edge per allocated block. -/
def storeGraph (m : Memory) : AccessGraph where
  nodes := storeRoot :: m.blocks.map (fun p => blockNode p.1)
  edges := m.blocks.filterMap (fun p =>
    if p.2.isAllocated then
      some { source := storeRoot, target := blockNode p.1 }
    else none)

/-- `Node.mk` is injective (the node is a named wrapper). -/
theorem mk_inj {s t : String} (h : Node.mk s = Node.mk t) : s = t := by
  injection h

/-- The root is never a block node (a block node is all `'x'`, the root
is not). -/
theorem storeRoot_ne_blockNode (id : Morph.Core.BlockId) :
    storeRoot ≠ blockNode id := by
  intro h
  unfold storeRoot blockNode at h
  have hs : "ctx" = String.ofList (List.replicate id.id 'x') := mk_inj h
  have hlen := congrArg String.length hs
  have h3 : String.length "ctx" = 3 := rfl
  rw [h3, String.length_ofList, List.length_replicate] at hlen
  have hl := congrArg String.toList hs
  rw [← hlen, String.toList_ofList] at hl
  have hlist : (['c', 't', 'x'] : List Char) = List.replicate 3 'x' := hl
  simp at hlist

/-- Block nodes are injective (the encoding is a length-coding). -/
theorem blockNode_inj {a b : Morph.Core.BlockId}
    (h : blockNode a = blockNode b) : a = b := by
  unfold blockNode at h
  have hs := mk_inj h
  have hl : List.replicate a.id 'x' = List.replicate b.id 'x' :=
    String.ofList_inj.mp hs
  have hlen := congrArg List.length hl
  rw [List.length_replicate, List.length_replicate] at hlen
  cases a
  cases b
  simpa using hlen

/-- A listed block is a node. -/
theorem blockNode_mem_nodes {m : Memory} {id : Morph.Core.BlockId} {b : Block}
    (h : (id, b) ∈ m.blocks) : blockNode id ∈ (storeGraph m).nodes := by
  unfold storeGraph
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)

/-- The graph's edges are exactly the root edges of the allocated listed
blocks. -/
theorem mem_edges_iff {m : Memory} {e : Edge} :
    e ∈ (storeGraph m).edges ↔
      ∃ p ∈ m.blocks, p.2.isAllocated = true ∧
        e = { source := storeRoot, target := blockNode p.1 } := by
  unfold storeGraph
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hpe⟩
    by_cases h : p.2.isAllocated = true
    · rw [if_pos h] at hpe
      exact ⟨p, hp, h, (Option.some.inj hpe).symm⟩
    · rw [if_neg h] at hpe
      exact absurd hpe (by simp)
  · rintro ⟨p, hp, h, rfl⟩
    exact ⟨p, hp, by rw [if_pos h]⟩

/-- Every edge's endpoints are nodes: the store graph is well formed. -/
theorem storeGraph_edges_valid (m : Memory) : (storeGraph m).edges_valid := by
  intro e he
  rw [mem_edges_iff] at he
  obtain ⟨p, hp, _, rfl⟩ := he
  exact ⟨by unfold storeGraph; exact List.mem_cons_self .., blockNode_mem_nodes hp⟩

/-- The store graph satisfies the spec's well-formedness. -/
theorem storeGraph_well_formed (m : Memory) :
    AccessGraph.well_formed (storeGraph m) :=
  storeGraph_edges_valid m

/-- **`Allowed` at the root is the store's allocation predicate**: the
root reaches a block node exactly when that id is listed and allocated. -/
theorem allowed_root_iff (m : Memory) (id : Morph.Core.BlockId)
    (op : Operation) :
    Allowed (storeGraph m) storeRoot (blockNode id) op ↔
      ∃ b, (id, b) ∈ m.blocks ∧ b.isAllocated = true := by
  unfold Allowed Path.exists
  rw [show (storeRoot = blockNode id) ↔ False from
    ⟨fun h => storeRoot_ne_blockNode id h, False.elim⟩]
  simp only [false_or]
  constructor
  · rintro ⟨e, he, hsrc, htgt⟩
    rw [mem_edges_iff] at he
    obtain ⟨p, hp, hail, rfl⟩ := he
    obtain ⟨qid, qb⟩ := p
    simp only at hp hail htgt
    have hid : qid = id := blockNode_inj (by simpa using htgt)
    rw [← hid]
    exact ⟨qb, hp, hail⟩
  · rintro ⟨b, hb, hail⟩
    exact ⟨{ source := storeRoot, target := blockNode id }, by
      rw [mem_edges_iff]
      exact ⟨(id, b), hb, hail, rfl⟩, rfl, rfl⟩

/-- The spec's connectivity-enforcement theorem transfers to the store
graph (its hypothesis is the definition unfolded). -/
theorem storeGraph_connectivity (m : Memory) (subject object : Node)
    (op : Operation) :
    Allowed (storeGraph m) subject object op ↔
      Path.exists (storeGraph m) subject object :=
  thm_connectivity_enforcement (fun _ _ _ => Iff.rfl) subject object op

/-- A permitted block node resolves in the store (authority names only
live blocks). -/
theorem allowed_root_getBlock? {m : Memory} {id : Morph.Core.BlockId}
    {op : Operation} (h : Allowed (storeGraph m) storeRoot (blockNode id) op) :
    ∃ b, m.getBlock? id = some b := by
  rw [allowed_root_iff] at h
  obtain ⟨b, hb, _⟩ := h
  obtain ⟨b', hb'⟩ := Morph.StoreEval.getBlock?_some_of_mem hb
  exact ⟨b', by simpa [Memory.getBlock?] using hb'⟩

/-- A resolved allocated block is permitted at the root (the rights
predicate implies `Allowed`). -/
theorem allowed_root_of_getBlock? {m : Memory} {id : Morph.Core.BlockId}
    {b : Block} {op : Operation} (h : m.getBlock? id = some b)
    (halloc : b.isAllocated = true) :
    Allowed (storeGraph m) storeRoot (blockNode id) op := by
  rw [allowed_root_iff]
  exact ⟨b, Morph.StoreEval.mem_of_getBlock? h, halloc⟩

end Morph.Specs.SecurityOCap
