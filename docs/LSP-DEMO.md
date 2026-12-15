# The Language Server — a worked demo (T1's diagnostics MVP)

Every frame below is captured verbatim from `morph lsp` at the
diagnostics-MVP commit (2026-12-15). The server speaks the Language
Server Protocol over stdio: Content-Length framing, hand-rolled JSON
(no dependencies), and parse diagnostics with structured positions —
the parser's `ParseError {message, line, col}` maps directly to LSP
ranges.

## The session

A client opens a clean document, edits it into a broken one, and
shuts down. The editor's outgoing frames (side input) and the server's
responses (captured):

1. **initialize** — the server declares its capabilities:

```json
{"jsonrpc":"2.0","id":1,"result":{"capabilities":{"textDocumentSync":1}}}
```

2. **textDocument/didOpen** of the clean document `let x = 5; print
   (x + true); 0` — no diagnostics:

```json
{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///demo.hum","diagnostics":[]}}
```

(The type error `x + true` is *not* published — see the limitations
below.)

3. **textDocument/didChange** to the broken `let x = ;` — the
   parse error publishes live, with the position the parser attached:

```json
{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///demo.hum","diagnostics":[{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"severity":1,"message":"failed to parse"}]}}
```

4. **shutdown** → `{"jsonrpc":"2.0","id":2,"result":null}`, then
   **exit** → the server quits.

Every frame above validates as JSON (checked mechanically during the
capture).

## Where the positions come from

`Morph.Frontend.parseProgram` returns structured
`ParseError {message, line, col}` records; the LSP layer converts each
to a diagnostic by subtracting one from line and column (LSP is
0-based). The parser's positions are the same ones `morph run` prints
(`line 1, col 1: failed to parse`) — one source of truth.

## The honest limitations (as of the diagnostics MVP)

- **Parse diagnostics only.** The type checker's messages carry no
  positions yet (`formatTypeError` is unpositioned), so type errors
  are not published. The C9 explainer's messages would map to
  diagnostics once the checker carries spans.
- **Hover and go-to-definition are not implemented** — the workshop
  row's remaining scope. The `TypeEnv.lookup`-based hover needs a
  position-to-symbol map over the parsed AST.
- **JSON parsing is substring-based** (char-list search, not a real
  parser) — sufficient for the flat shapes this server consumes, and
  the emitter side is checked to be valid JSON mechanically.
- **Full-sync only** (`textDocumentSync: 1`): every change carries the
  whole document text; incremental sync is not negotiated.
- `initialized`, `$/cancelRequest` and unknown notifications are
  ignored (per protocol); `$/logTrace`-style telemetry is not sent.
