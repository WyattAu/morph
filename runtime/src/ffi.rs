//! C ABI surface the compiled pipeline links against (`morph-clif`).
//!
//! These are the runtime functions the emitted CLIF imports: a call in the
//! artifact to `morph_print_i64` / `morph_print_bool` becomes a relocation
//! against these symbols, resolved when the driver links the runtime library
//! ahead of the program object. They print exactly what `morph run` prints
//! for the same value (the differential corpus compares the two byte for
//! byte), each on its own line.

/// Prints one integer in decimal, followed by a newline — the same rendering
/// `morph run` uses for integer values.
#[no_mangle]
pub extern "C" fn morph_print_i64(v: i64) {
    println!("{v}");
}

/// Prints one boolean as `true`/`false`, followed by a newline — the same
/// rendering `morph run` uses for boolean values.
#[no_mangle]
pub extern "C" fn morph_print_bool(v: i8) {
    println!("{}", if v != 0 { "true" } else { "false" });
}

/// Prints the `len` bytes at `ptr` followed by a newline — the same
/// rendering `morph run` uses for string values. The ABI for string
/// literals: the emitter materializes the bytes on the stack (i64-packed
/// stores) and passes (address, length); UTF-8 well-formedness is the
/// frontend's contract, the bytes go out as-is.
#[no_mangle]
pub extern "C" fn morph_print_str(ptr: i64, len: i64) {
    use std::io::Write;
    let bytes = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    let mut out = std::io::stdout();
    let _ = out.write_all(bytes);
    let _ = out.write_all(b"\n");
}
