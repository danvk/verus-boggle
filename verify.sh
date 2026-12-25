#!/bin/bash
# Check every proof. Set VERUS to the verus binary if it isn't on your PATH.
set -o errexit
cd "$(dirname "$0")" > /dev/null
"${VERUS:-verus}" src/orderly_bound.rs --triggers-mode silent
