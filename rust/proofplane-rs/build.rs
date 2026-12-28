use std::env;
use std::path::PathBuf;

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let build_dir = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.join("build"))
        .expect("proofplane/build directory not found");

    println!("cargo:rustc-link-search=native={}", build_dir.display());
    println!("cargo:rustc-link-lib=dylib=proofplane");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", build_dir.display());
    println!("cargo:rerun-if-changed={}/libproofplane.so", build_dir.display());
}
