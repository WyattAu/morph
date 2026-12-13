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

/// Reads one line from stdin (the trailing newline stripped; an empty
/// string at EOF), NUL-terminates it into a runtime-owned buffer, and
/// returns the address — the read builtin's ABI: the caller treats the
/// register as a string value and materializes/prints it like any
/// other. The buffer is intentionally leaked: the runtime owns every
/// string it hands out, and lines are small.
#[no_mangle]
pub extern "C" fn morph_read_line() -> i64 {
    let mut line = String::new();
    let _ = std::io::stdin().read_line(&mut line);
    let line = line.trim_end_matches('\n').trim_end_matches('\r');
    let mut buf = line.as_bytes().to_vec();
    buf.push(0);
    let slice = buf.into_boxed_slice();
    Box::into_raw(slice) as *mut u8 as i64
}

/// Renders an i64 in decimal (the same rendering `morph run`'s printer
/// uses), NUL-terminates it into a runtime-owned buffer, and returns
/// the address — the str builtin's ABI. The buffer is intentionally
/// leaked: the runtime owns every string it hands out, and decimal
/// renderings are small.
#[no_mangle]
pub extern "C" fn morph_int_to_string(v: i64) -> i64 {
    let mut buf = format!("{}", v).into_bytes();
    buf.push(0);
    Box::into_raw(buf.into_boxed_slice()) as *mut u8 as i64
}

/// Concatenates the NUL-terminated bytes at `a` and `b` into a fresh
/// runtime-owned buffer and returns its address — the concat builtin's
/// ABI. The inputs are unchanged; the result is intentionally leaked
/// (the runtime owns every string it hands out).
#[no_mangle]
pub extern "C" fn morph_str_concat(a: i64, b: i64) -> i64 {
    unsafe {
        let read_cstr = |p: i64| -> Vec<u8> {
            let mut ptr = p as *const u8;
            let mut out = Vec::new();
            loop {
                let byte = *ptr;
                if byte == 0 {
                    break;
                }
                out.push(byte);
                ptr = ptr.add(1);
            }
            out
        };
        let mut buf = read_cstr(a);
        buf.extend_from_slice(&read_cstr(b));
        buf.push(0);
        Box::into_raw(buf.into_boxed_slice()) as *mut u8 as i64
    }
}

/// Finds the first occurrence of the NUL-terminated `needle` in the
/// NUL-terminated `hay` (the UTF-8 byte views) and returns its byte
/// index, or -1 when absent; the empty needle occurs at 0 — the find
/// builtin's ABI, the same search the interpreter computes.
#[no_mangle]
pub extern "C" fn morph_str_search(hay: i64, needle: i64) -> i64 {
    unsafe {
        let read_cstr = |p: i64| -> Vec<u8> {
            let mut ptr = p as *const u8;
            let mut out = Vec::new();
            loop {
                let byte = *ptr;
                if byte == 0 {
                    break;
                }
                out.push(byte);
                ptr = ptr.add(1);
            }
            out
        };
        let h = read_cstr(hay);
        let n = read_cstr(needle);
        if n.len() > h.len() {
            return -1;
        }
        for i in 0..=(h.len() - n.len()) {
            if h[i..i + n.len()] == n[..] {
                return i as i64;
            }
        }
        -1
    }
}

/// Copies the byte range `[from, to)` of the NUL-terminated bytes at
/// `hay` into a fresh runtime-owned NUL-terminated buffer and returns
/// its address — the slice builtin's ABI. The bounds drop out-of-range
/// bytes harmlessly (the interpreter's drop/take discipline); the
/// result is intentionally leaked (the runtime owns every string it
/// hands out).
#[no_mangle]
pub extern "C" fn morph_str_slice(hay: i64, from: i64, to: i64) -> i64 {
    unsafe {
        let mut ptr = hay as *const u8;
        let mut bytes = Vec::new();
        loop {
            let byte = *ptr;
            if byte == 0 {
                break;
            }
            bytes.push(byte);
            ptr = ptr.add(1);
        }
        let start = from.clamp(0, bytes.len() as i64) as usize;
        let end = to.clamp(0, bytes.len() as i64) as usize;
        let lo = start.min(end);
        let mut buf = bytes[lo..end.max(lo)].to_vec();
        buf.push(0);
        Box::into_raw(buf.into_boxed_slice()) as *mut u8 as i64
    }
}

/// Counts the NUL-terminated bytes at `ptr` (excluding the
/// terminator) — the len builtin's ABI: the UTF-8 byte count, the same
/// count the interpreter computes for string values.
#[no_mangle]
pub extern "C" fn morph_str_len(ptr: i64) -> i64 {
    unsafe {
        let mut p = ptr as *const u8;
        let mut n: i64 = 0;
        while *p != 0 {
            n += 1;
            p = p.add(1);
        }
        n
    }
}

/// Prints the NUL-terminated bytes at `ptr` followed by a newline — the
/// same rendering `morph run` uses for string values. The ABI for
/// strings: the emitter materializes the bytes NUL-terminated on the
/// stack (i64-packed stores) and passes the address; UTF-8
/// well-formedness and the absence of NUL in source literals are the
/// frontend's contract, the bytes go out as-is.
#[no_mangle]
pub extern "C" fn morph_print_str(ptr: i64) {
    use std::io::Write;
    let mut out = std::io::stdout();
    let mut p = ptr as *const u8;
    unsafe {
        while *p != 0 {
            let _ = out.write_all(std::slice::from_ref(&*p));
            p = p.add(1);
        }
    }
    let _ = out.write_all(b"\n");
}
