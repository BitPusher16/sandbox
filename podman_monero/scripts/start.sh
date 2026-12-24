#!/usr/bin/env bash
# Start the installed units. Quadlet [Install] sections start them on the next login too.
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

[[ -f "${QUADLET_DIR}/monero-i2pd.container" ]] || die "units are not installed. Run scripts/install.sh"
[[ -f "${QUADLET_DIR}/monero-monerod.container" ]] || die "monerod unit is missing. Run scripts/install.sh"

systemctl --user daemon-reload
warn_linger

systemctl --user start monero-stack-pod.service
systemctl --user start monero-i2pd.service monero-monerod.service

if [[ -f "${QUADLET_DIR}/monero-p2pool.container" && -f "${QUADLET_DIR}/monero-xmrig.container" ]]; then
    systemctl --user start monero-p2pool.service monero-xmrig.service
    printf 'started i2pd, monerod, p2pool, and xmrig\n'
else
    printf 'started i2pd and monerod\n'
    printf 'p2pool and xmrig are not installed yet. See scripts/install.sh.\n'
fi

printf 'monerod sync can take a long time. Watch it with scripts/logs.sh monerod\n'
