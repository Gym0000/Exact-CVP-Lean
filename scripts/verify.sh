#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "[1/2] Building Theorem12Client (including ReleaseTheorem12 and all dependencies)..."
lake build Theorem12Client

echo "[2/2] Checking axioms of the 10 exported declarations in Theorem12Client..."
OUT="$(lake env lean src/Theorem12Client.lean 2>&1)"
printf '%s\n' "$OUT"

printf '%s\n' "$OUT" | awk '
  /^'\''(CheckCVP12\.build|CVPRelease\.ReleaseImage\.compile)'\'' does not depend on any axioms$/ {
    if (!($1 in ok)) count++
    ok[$1] = 1
    next
  }
  /^'\''(CVPRelease\.ReleaseImage\.(quantitative_reduction|applied|scaled|estimates_closed|reduction_closed)|CVPRelease\.theorem12|CheckCVP12\.(applied|quantitative))'\'' depends on axioms: \[/ {
    line = $0
    sub(/^.*depends on axioms: \[/, "", line)
    sub(/\]$/, "", line)
    n = split(line, axs, ", ")
    for (i = 1; i <= n; i++) {
      if (axs[i] != "propext" && axs[i] != "Classical.choice" && axs[i] != "Quot.sound") {
        print "Disallowed axiom detected: " axs[i] > "/dev/stderr"
        exit 1
      }
    }
    if (!($1 in ok)) count++
    ok[$1] = 1
    next
  }
  {
    print "Unexpected output line in axiom check: " $0 > "/dev/stderr"
    exit 1
  }
  END {
    if (count != 10) {
      print "Expected 10 checked declarations, got " count > "/dev/stderr"
      exit 1
    }
  }
'

echo "Verification passed: Theorem12Client built cleanly; the compiled builder uses no axioms, and CVPRelease.theorem12 (together with all checked theorem declarations in Theorem12Client) depends only on [propext, Classical.choice, Quot.sound]."
