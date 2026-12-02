#!/bin/zsh
# Run from the repository's formal/ directory with its prepared .build and work/ paths.
set -eu
source ../../work/dary-lean-env.sh
review_dir=../runs/dary/formal-review/ternary-repair
review_build=$(mktemp -d)
mkdir -p "$review_build/Dary"
for cached in "$PWD"/.build/Dary/*.olean; do
  case "${cached:t}" in
    CarryTernaryRoom.olean|CarryTernaryAssembly.olean|CarryTernaryCenter.olean) ;;
    *) ln -s "$cached" "$review_build/Dary/${cached:t}" ;;
  esac
done
export LEAN_PATH="$review_build:$PWD/.build:$DARY_DEPENDENCY_PATH"
../../work/formal-resume/lean-one --version
for module in CarryTernaryRoom CarryTernaryAssembly CarryTernaryCenter; do
  echo "Checking $module"
  ../../work/formal-resume/lean-one -o "$review_build/Dary/$module.olean" "Dary/$module.lean"
done
../../work/formal-resume/lean-one --stdin < "$review_dir/check.lean"
