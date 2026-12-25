// rustc main.rs -L . -l static=series
use std::ffi::{c_char, c_void, CStr};

/// A value that only the library looks into.
#[repr(C)]
struct Series {
    _private: [u8; 0],
}

extern "C" {
    fn series_new(name: *const c_char, size: usize) -> *mut Series;
    fn series_add(s: *mut Series, x: f64) -> *mut Series;
    fn series_mean(s: *mut Series) -> f64;
    fn series_report(s: *mut Series, size: *mut usize) -> *mut c_char;
    fn series_drop(s: *mut Series);
    fn free(p: *mut c_void);
}

fn main() {
    let name = "speed";
    // SAFETY: what series.h asks for. `s` is replaced where a function takes it, and not used after `series_drop`.
    unsafe {
        let mut s = series_new(name.as_ptr().cast(), name.len());
        for i in 1..=4 {
            s = series_add(s, 2.5 * f64::from(i));
        }
        let report = series_report(s, std::ptr::null_mut());
        println!("{}\nmean {:.2}", CStr::from_ptr(report).to_string_lossy(), series_mean(s));
        free(report.cast());
        series_drop(s);
    }
}
