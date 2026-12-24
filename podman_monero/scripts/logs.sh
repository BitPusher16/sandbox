#!/usr/bin/env bash
# Follow journald logs. Pass i2pd, monerod, p2pool, xmrig, or all (the default).
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

target="${1:-all}"
units=()

case "$target" in
    all)
        units=(monero-i2pd monero-monerod monero-p2pool monero-xmrig)
        ;;
    i2pd | monerod | p2pool | xmrig)
        units=("monero-${target}")
        ;;
    *)
        die "usage: logs.sh [i2pd|monerod|p2pool|xmrig|all]"
        ;;
esac

args=()
for unit in "${units[@]}"; do
    args+=(-u "${unit}.service")
done

exec journalctl --user "${args[@]}" -f
