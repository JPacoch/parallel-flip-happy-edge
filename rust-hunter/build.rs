use std::env;
use std::path::PathBuf;

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let repo_root = manifest_dir
        .parent()
        .expect("rust-hunter must live under repo root");
    let cadical_src = repo_root.join("tools/cadical/src");
    let cadical_build = repo_root.join("tools/cadical/build");

    assert!(
        cadical_build.join("libcadical.a").exists(),
        "Expected prebuilt CaDiCaL static library at {}",
        cadical_build.join("libcadical.a").display()
    );

    println!("cargo:rerun-if-changed=csrc/cadical_shim.cpp");
    println!(
        "cargo:rerun-if-changed={}",
        cadical_build.join("libcadical.a").display()
    );

    cc::Build::new()
        .cpp(true)
        .file("csrc/cadical_shim.cpp")
        .include(&cadical_src)
        .flag_if_supported("-std=c++17")
        .opt_level(3)
        .compile("rh_cadical_shim");

    println!(
        "cargo:rustc-link-search=native={}",
        cadical_build.display()
    );
    println!("cargo:rustc-link-lib=static=cadical");
    println!("cargo:rustc-link-lib=dylib=stdc++");
}
