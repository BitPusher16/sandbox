#!/usr/bin/env bash
# Print .b32.i2p addresses from the i2pd log. Use the p2pool tunnel address.
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

if ! podman container exists monero-i2pd; then
    die "monero-i2pd is not created yet. Run scripts/start.sh and wait for i2pd to finish its first start."
fi

mapfile -t lines < <(podman logs monero-i2pd 2>&1 | grep -E '\.b32\.i2p' || true)

if [[ "${#lines[@]}" -eq 0 ]]; then
    printf 'no .b32.i2p address in the i2pd log yet.\n'
    printf 'give the router a minute, then run this again.\n'
    printf 'if it stays empty: scripts/logs.sh i2pd\n'
    exit 1
fi

printf 'log lines that contain an I2P address:\n'
printf '%s\n' "${lines[@]}"
printf '\n'
printf 'put the p2pool tunnel address (a .b32.i2p name, no port) in I2P_ADDRESS.\n'
printf 'that address becomes linked to the mining wallet once P2Pool broadcasts it.\n'
