#!/usr/bin/env bash
# Pull the configured images and restart the units that are installed.
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

[[ -f "${QUADLET_DIR}/monero-i2pd.container" ]] || die "units are not installed. Run scripts/install.sh"

podman pull "$I2PD_IMAGE"
podman pull "$MONEROD_IMAGE"
podman pull "$P2POOL_IMAGE"
podman pull "$XMRIG_IMAGE"

systemctl --user daemon-reload
systemctl --user restart monero-i2pd.service monero-monerod.service

if [[ -f "${QUADLET_DIR}/monero-p2pool.container" ]]; then
    systemctl --user restart monero-p2pool.service
fi
if [[ -f "${QUADLET_DIR}/monero-xmrig.container" ]]; then
    systemctl --user restart monero-xmrig.service
fi

printf 'pulled images and restarted installed units\n'
printf 'pin the image lines in config.env to digests if you want updates to be manual after this\n'
