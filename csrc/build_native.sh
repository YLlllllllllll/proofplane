#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$ROOT/lean"
CSRC_DIR="$ROOT/csrc"
BUILD_DIR="$ROOT/build"
PY_PKG_DIR="$ROOT/python/proofplane"

mkdir -p "$BUILD_DIR" "$PY_PKG_DIR"

echo "[1/4] Building Lean 4 verified kernel & ExportABI C-IR..."
(cd "$LEAN_DIR" && lake build ProofPlane.ExportABI ProofPlane.AxiomAudit)

LEAN_PREFIX="$(cd "$LEAN_DIR" && lean --print-prefix)"
EXPORT_C="$LEAN_DIR/.lake/build/ir/ProofPlane/ExportABI.c"
PY_INC="$(python3 -c 'import sysconfig; print(sysconfig.get_path("include"))')"
EXT_SUFFIX="$(python3 -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')"

echo "[2/4] Compiling standalone zero-dep C99 library (libproofplane.so)..."
gcc -O3 -fPIC -ffunction-sections -fdata-sections -shared \
    -I"${LEAN_PREFIX}/include" \
    "$EXPORT_C" \
    -Wl,--gc-sections \
    -Wl,--version-script="$CSRC_DIR/proofplane.ver" \
    -Wl,-z,defs \
    -o "$BUILD_DIR/libproofplane.so"
strip --strip-unneeded "$BUILD_DIR/libproofplane.so"

echo "[3/4] Compiling zero-dep CPython C-API extension (_native${EXT_SUFFIX})..."
gcc -O3 -fPIC -ffunction-sections -fdata-sections -shared \
    -I"${LEAN_PREFIX}/include" \
    -I"$CSRC_DIR" \
    -I"$PY_INC" \
    "$EXPORT_C" \
    "$CSRC_DIR/_native_py.c" \
    -lm \
    -Wl,--gc-sections \
    -Wl,--version-script="$CSRC_DIR/_native_py.ver" \
    -o "$PY_PKG_DIR/_native${EXT_SUFFIX}"
strip --strip-unneeded "$PY_PKG_DIR/_native${EXT_SUFFIX}"

echo "[4/4] Auditing zero runtime dependencies & exported Lean symbols..."
for bin in "$BUILD_DIR/libproofplane.so" "$PY_PKG_DIR/_native${EXT_SUFFIX}"; do
    if ldd "$bin" | grep -qi "leanshared"; then
        echo "ERROR: $bin unexpectedly links libleanshared.so!" >&2
        exit 1
    fi
done
SYM_COUNT="$(nm -D "$BUILD_DIR/libproofplane.so" | grep -c ' T pp_')"
if [ "$SYM_COUNT" -ne 17 ]; then
    echo "ERROR: expected 17 exported pp_* symbols, got $SYM_COUNT" >&2
    exit 1
fi

echo "=== BUILD SUCCESS ==="
ls -lh "$BUILD_DIR/libproofplane.so" "$PY_PKG_DIR/_native${EXT_SUFFIX}"
echo "--- ldd libproofplane.so ---"
ldd "$BUILD_DIR/libproofplane.so"
echo "--- exported pp_* symbols ($SYM_COUNT) ---"
nm -D "$BUILD_DIR/libproofplane.so" | grep ' T pp_'
