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

4. **textDocument/hover** on the `x` at line 1, character 7 (the
   document is `let x = 5; print (x + 1); 0` — the second `x`):

```json
{"jsonrpc":"2.0","id":2,"result":{"contents":{"kind":"plaintext","value":"let-bound variable `x` (declared at line 1)"},"range":{"start":{"line":1,"character":7},"end":{"line":1,"character":8}}}}
```

5. **textDocument/definition** on the same symbol — the `let`-binding's
   position (line 0, character 4):

```json
{"jsonrpc":"2.0","id":3,"result":{"uri":"file:///demo.hum","range":{"start":{"line":0,"character":4},"end":{"line":0,"character":4}}}}
```

6. **shutdown** → `{"jsonrpc":"2.0","id":2,"result":null}`, then
   **exit** → the server quits.

Every frame above validates as JSON (checked mechanically during the
capture).

## Where the positions come from

`Morph.Frontend.parseProgram` returns structured
`ParseError {message, line, col}` records; the LSP layer converts each
to a diagnostic by subtracting one from line and column (LSP is
0-based). The parser's positions are the same ones `morph run` prints
(`line 1, col 1: failed to parse`) — one source of truth.

## The editor demo (T1's last row): a real Neovim session

The server driven by Neovim 0.13's built-in LSP client, headless, via
`docs/lsp-demo.nvim.lua` (`nvim --headless -u NONE -l docs/lsp-demo.nvim.lua`
from the repo root). Captured 2026-12-15:

```console
demo_bad.hum diagnostics (from nvim.diagnostic):
  diagnostic: [ERROR] 0:0 failed to parse
hover at 1:7 -> let-bound variable `x` (declared at line 1)
definition at 1:7 -> file:///tmp/opencode/demo_ok.hum 0:4
```

The diagnostics arrive through Neovim's own diagnostic pipeline
(`vim.diagnostic.get`), the hover and the definition through
`vim.lsp.buf_request` on the real document. For interactive use, attach
the client on the filetype:

```lua
vim.api.nvim_create_autocmd('FileType', {
  pattern = 'morph',
  callback = function()
    vim.lsp.start({ name = 'morph', cmd = { 'morph', 'lsp' }, root_dir = vim.fn.getcwd() })
  end,
})
```

(One driver fix made the live session possible: the server now flushes
stdout after every frame — an interactive client keeps the pipe open,
so an unflushed frame is invisible.)

## The honest limitations (as of the diagnostics MVP)

- **Parse diagnostics only.** The type checker's messages carry no
  positions yet (`formatTypeError` is unpositioned), so type errors
  are not published. The C9 explainer's messages would map to
  diagnostics once the checker carries spans.
- **Hover text is lexical, not typed**: it reports the let-binding and
  its declaration line (found by a token scan — `let` followed by the
  identifier); the checker's types are not attached to symbols yet.
  Type-carrying hover needs the position-to-symbol map over the
  typechecked AST.
- **JSON parsing is substring-based** (char-list search, not a real
  parser) — sufficient for the flat shapes this server consumes, and
  the emitter side is checked to be valid JSON mechanically.
- **Full-sync only** (`textDocumentSync: 1`): every change carries the
  whole document text; incremental sync is not negotiated.
- `initialized`, `$/cancelRequest` and unknown notifications are
  ignored (per protocol); `$/logTrace`-style telemetry is not sent.
