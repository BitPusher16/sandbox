#!/usr/bin/env bash
# Stop the stack. Leaves the quadlets in place, so the next login can start them again.
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

for unit in monero-xmrig monero-p2pool monero-monerod monero-i2pd monero-stack-pod; do
    stop_unit "$unit"
done

printf 'stopped monero-stack units\n'
printf 'the quadlets are still installed. scripts/uninstall.sh removes them.\n'
