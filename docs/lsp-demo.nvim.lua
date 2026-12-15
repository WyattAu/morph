-- T1's editor demo: a real Neovim LSP session against `morph lsp`.
-- Run headless from the repo root:
--   nvim --headless -u NONE -l docs/lsp-demo.nvim.lua
local root = vim.fn.getcwd()
local morph = root .. '/.lake/build/bin/morph'

local function start()
  return vim.lsp.start({
    name = 'morph',
    cmd = { morph, 'lsp' },
    root_dir = root,
    capabilities = {},
  })
end

local function shown_diags(buf)
  local out = {}
  for _, d in ipairs(vim.diagnostic.get(buf)) do
    table.insert(out, string.format('  diagnostic: [%s] %d:%d %s',
      ({ 'ERROR', 'WARN', 'INFO', 'HINT' })[d.severity or 1], d.lnum, d.col, d.message))
  end
  return out
end

-- 1. a broken document: the parse diagnostic arrives live
vim.cmd('edit /tmp/opencode/demo_bad.hum')
vim.bo.filetype = 'morph'
local client = start()
assert(client, 'client did not start')
vim.wait(5000, function() return #vim.diagnostic.get(0) > 0 end)
print('demo_bad.hum diagnostics (from nvim.diagnostic):')
for _, line in ipairs(shown_diags(0)) do print(line) end
vim.cmd('bdelete!')

-- 2. a clean document: hover and go-to-definition on the second `x`
vim.cmd('edit /tmp/opencode/demo_ok.hum')
vim.bo.filetype = 'morph'
start()
local buf = vim.api.nvim_get_current_buf()
vim.wait(3000, function() return vim.lsp.get_clients({ bufnr = buf })[1] ~= nil end)

local hover_result
vim.lsp.buf_request(buf, 'textDocument/hover',
  { textDocument = vim.lsp.util.make_text_document_params(buf),
    position = { line = 1, character = 7 } },
  function(_, result) hover_result = result end)
vim.wait(5000, function() return hover_result ~= nil end)
if hover_result and hover_result.contents then
  print('hover at 1:7 -> ' .. hover_result.contents.value)
end

local def_result
vim.lsp.buf_request(buf, 'textDocument/definition',
  { textDocument = vim.lsp.util.make_text_document_params(buf),
    position = { line = 1, character = 7 } },
  function(_, result) def_result = result end)
vim.wait(5000, function() return def_result ~= nil end)
if def_result then
  local loc = def_result[1] or def_result
  print(string.format('definition at 1:7 -> %s %d:%d',
    loc.uri, loc.range.start.line, loc.range.start.character))
end

vim.cmd('qa!')
