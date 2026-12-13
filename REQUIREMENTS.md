# Requirements: morph

## IO lane

Declared per the io-lanes contract (2026-12-13). Lanes: `native-only`,
`io_uring`, `both` (IO behind a trait), `wasm` (pure logic, stdio, clock, fs).

| Crate | Lane | Reason |
|-------|------|--------|
| compiler | wasm | Pure compilation logic; no IO. |
| runtime | native-only | Thread-oriented work-stealing runtime (`WorkerThread`, `RwLock`, atomics); `std::thread` is not available on wasm32. |
| cli | native-only | Host process entry/exit and filesystem access. |
| codegen | native-only | Invokes the host C compiler via `Command`. |
