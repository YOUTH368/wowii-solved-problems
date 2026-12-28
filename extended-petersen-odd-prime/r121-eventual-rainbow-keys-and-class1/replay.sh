#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
BASE0="$(cd "../r88-divisor-hamilton-construction" && pwd)"
(cd "$BASE0"; echo "200f09df7dc97ddd634dcf35bf8e6ef39641bb104b521c1df8012aeb6b57e253  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE1="$(cd "../r89-prime-power-families" && pwd)"
(cd "$BASE1"; echo "e789b7c2938bf3a8cbe24b1a4f62df3cc5ee68ec9dd6869287a08eaddb7e2b40  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE2="$(cd "../r90-all-prime-power-exponential" && pwd)"
(cd "$BASE2"; echo "d870743ccaf8fdf5c90f4b9077bcf475dfc7b7b6d556edbeb0ea36e683b866f7  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE3="$(cd "../r91-semiprime-exponential" && pwd)"
(cd "$BASE3"; echo "9c7801cf99657854cec53dad5844e803a9ce7ba611aacf6a5d52e6eba074ce38  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE4="$(cd "../r92-all-semiprimes-p5" && pwd)"
(cd "$BASE4"; echo "026cf85cb6b934b42c2b7206f9ebb137876925e320f054876dd198de3132a960  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE5="$(cd "../r93-all-distinct-odd-semiprimes" && pwd)"
(cd "$BASE5"; echo "803939798ab63428d1e4e7980286d195eff481cd821442f36723319641a9719e  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE6="$(cd "../r94-three-semiprime-exponential" && pwd)"
(cd "$BASE6"; echo "625b1bdf5b9d5d86649744d2bb236e6efa2df3f0f0f0ff78822a96f3d87b3739  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE7="$(cd "../r95-general-odd-row-twist" && pwd)"
(cd "$BASE7"; echo "64ff237485235bd6c7663faf263fc6e129c478bcb081091a8b5b9ecba5993c60  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE8="$(cd "../r96-universal-unit-parity-criterion" && pwd)"
(cd "$BASE8"; echo "50620196a206b09db3009c32fa78918108f31604c6ff1976f4a34a842eaabc9b  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE9="$(cd "../r97-scalar-reserve-exponential" && pwd)"
(cd "$BASE9"; echo "a821e47b5507e22f1e387027833ce8f97de66e75b5aab1411fdc0ddb1d0dead7  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE10="$(cd "../r98-fixed-radical-exponential" && pwd)"
(cd "$BASE10"; echo "8794632fc5e14c4e1c34eb2f1d50607d1d5467d678c4717e880c7f9c61a3022e  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE11="$(cd "../r99-density-coefficient-reserve" && pwd)"
(cd "$BASE11"; echo "cf32f3781fad3979aeeeead4c4cb4e62e724857d16539dc08f487c75e9d62e88  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE12="$(cd "../r100-whole-block-bfm-family" && pwd)"
(cd "$BASE12"; echo "746025127dcd717349d41a6cd93c08c187d4f663a5a03d072f850243213ac585  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE13="$(cd "../r101-unconditional-odd-cyclic-bfm" && pwd)"
(cd "$BASE13"; echo "b58ab55933ddcd4f32886a07ebb8911325b974aea8f1cc3abcd30c1c1589e7b2  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE14="$(cd "../r102-mixed-block-exponential" && pwd)"
(cd "$BASE14"; echo "146f184ac395802814de0df7e1e1bfa9d228a7e96356b88df638c571a617450f  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE15="$(cd "../r103-broad-slot-switching-and-isomorphism" && pwd)"
(cd "$BASE15"; echo "3e4f3163a0b491030d0b0101ec24e189eb8d6473dd4084698b384e669501aa2b  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE16="$(cd "../r104-broad-actual-families-and-layer-rigidity" && pwd)"
(cd "$BASE16"; echo "3588a88a7a08f9c3e7f16e8051b64424c74b9792c6ac3f41ad7ee68d7a37abf2  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE17="$(cd "../r105-complete-dependent-component-product" && pwd)"
(cd "$BASE17"; echo "8f21353788b1364414b041d94457849e88eca8d54c68e0fa000878bd8947f24a  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE18="$(cd "../r106-uniform-growth-and-isomorphism-limits" && pwd)"
(cd "$BASE18"; echo "3e34aa71d546cf7ad29c1b4022ab5f70c7848462c43b6d9dafdf880804b67de6  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE19="$(cd "../r107-variable-pairing-capacity" && pwd)"
(cd "$BASE19"; echo "f72d36882608ad9c6757fd67f719e1702ba1de047fde31a3a692ecb9fa8d3c39  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE20="$(cd "../r108-three-prime-capacity-and-binomial-band" && pwd)"
(cd "$BASE20"; echo "6d0027a2d6e19f94c2aebb11737b74520b5da3ec81c4645b9e9ab27853a748d7  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE21="$(cd "../r109-keyed-three-direction-decomposition" && pwd)"
(cd "$BASE21"; echo "b47b7759745882a88998ef06703e7444326f0feae56cfa371f68fe0f5eaadafa  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE22="$(cd "../r110-complete-semiprime-keyed-families" && pwd)"
(cd "$BASE22"; echo "a949467d97efc395c451166d1f94af4a7f0d12b286f87a20df7588e0bd759548  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE23="$(cd "../r111-universal-n21-and-rainbow-key-extensions" && pwd)"
(cd "$BASE23"; echo "be9ed40524e1048d6b7d63dce7d24cc8622d5cf6765ad20fba5d4413e27fa924  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE24="$(cd "../r112-universal-n33-and-closure-families" && pwd)"
(cd "$BASE24"; echo "513b737f20b3e0c69266ec3641e7d339c666d986e8676f5a39ea809701ed6821  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE25="$(cd "../r113-signed-cycle-and-multicycle-keys" && pwd)"
(cd "$BASE25"; echo "a1ee51abb5d47cec0f3cb573f08923b69f1ae262e90dea9feceb4903c612dd3b  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE26="$(cd "../r114-general-multiquartet-families" && pwd)"
(cd "$BASE26"; echo "e279e6523e4bacf78a6386d1ee666ac24ed2d924a2c4c0c6309233b9c79c845c  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE27="$(cd "../r115-linear-greedy-quartet-families" && pwd)"
(cd "$BASE27"; echo "22c4125d3f8b9f784d6c97c01100398c08719ff439a27cdefd0d9a0b40f439a7  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE28="$(cd "../r116-balanced-low-band-families" && pwd)"
(cd "$BASE28"; echo "beb3e982d06171f78f6d25bb744eabccb44edfd4efae7c51aeb44065994ce0cf  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE29="$(cd "../r117-finite-sparsity-and-key-transfer" && pwd)"
(cd "$BASE29"; echo "95c0970966cf8af241893d9e264432b503738fbe154a26c2b380843b8d9f496f  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE30="$(cd "../r118-local-blocks-and-translation-packing" && pwd)"
(cd "$BASE30"; echo "7a05f8d4a68803e13539eac487153db03dc825d68371e31fe4c43453fa9f81a4  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE31="$(cd "../r119-actual-sparse-pools-and-reserve-repair" && pwd)"
(cd "$BASE31"; echo "e938d0b23ed540d5744c635733e2f2102c75da1ff7c69283e56d347fdb977f6f  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
BASE32="$(cd "../r120-sparse-decomposition-and-matching-adapter" && pwd)"
(cd "$BASE32"; echo "3625c98af278d1784c9a159f1099185115aa25672e2e4ce5b56a1cead4fb159f  SHA256SUMS" | sha256sum -c -; sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; mkdir "$out/objects"
unset LEAN_SRC_PATH
: "${MATHLIB_PACKAGES:?Set path to pinned prebuilt Mathlib & sibling packages}"
external=""
while read -r p sha; do
 [ "$(git -C "$MATHLIB_PACKAGES/$p" rev-parse HEAD)" = "$sha" ]
 d="$MATHLIB_PACKAGES/$p/.lake/build/lib/lean"; [ ! -d "$d" ] || external="${external:+$external:}$d"
done < "$ROOT/external-pins.txt"
VENDOR="$(cd "../vendor-linearhadwiger-near-perfect" && pwd)"
(cd "$VENDOR"; echo "02d2be0ace0a3108c3fe3f74d6910d50cbea369ffc6d01791db4650370a9caf0  SHA256SUMS" | sha256sum -c -)
LEAN_BIN="$LEAN_BIN" MATHLIB_PACKAGES="$MATHLIB_PACKAGES" bash "$VENDOR/replay.sh" "$out/vendor"
export LEAN_PATH="$out/objects:$out/vendor/port:$external"
for pack in "$BASE0" "$BASE1" "$BASE2" "$BASE3" "$BASE4" "$BASE5" "$BASE6" "$BASE7" "$BASE8" "$BASE9" "$BASE10" "$BASE11" "$BASE12" "$BASE13" "$BASE14" "$BASE15" "$BASE16" "$BASE17" "$BASE18" "$BASE19" "$BASE20" "$BASE21" "$BASE22" "$BASE23" "$BASE24" "$BASE25" "$BASE26" "$BASE27" "$BASE28" "$BASE29" "$BASE30" "$BASE31" "$BASE32" "$ROOT"; do
 while read -r m; do
  (cd "$pack/lean"; "$LEAN_BIN" -j1 -DElab.async=false -DwarningAsError=true -o "$out/objects/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
  cmp "$out/$m.log" "$pack/verification/author/$m.log"
  cmp "$out/$m.log" "$pack/verification/neutral/$m.log"
  cat "$out/$m.log"
 done < "$pack/MODULES.txt"
done
echo 'PASS strict base + extension source-only replay'
