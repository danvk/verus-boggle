#!/bin/bash
# Check every proof. Set VERUS to the verus binary if it isn't on your PATH.
set -o errexit
cd "$(dirname "$0")" > /dev/null
"${VERUS:-verus}" src/lib.rs --crate-type=lib --triggers-mode silent
