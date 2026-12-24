#!/usr/bin/env bash
# Render quadlets into the user systemd directory. Does not start containers.
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

mkdir -p \
    "$QUADLET_DIR" \
    "${DATA_DIR}/config" \
    "${DATA_DIR}/i2pd" \
    "${DATA_DIR}/monero" \
    "${DATA_DIR}/p2pool"

cp "${ROOT}/config/i2pd.conf" "${DATA_DIR}/config/i2pd.conf"
cp "${ROOT}/config/i2pd-entrypoint.sh" "${DATA_DIR}/config/i2pd-entrypoint.sh"
chmod 755 "${DATA_DIR}/config/i2pd-entrypoint.sh"
render_template "${ROOT}/config/tunnels.conf.in" "${DATA_DIR}/config/tunnels.conf"

cp "${QUADLET_SRC}/monero-stack.pod" "${QUADLET_DIR}/monero-stack.pod"
render_template "${QUADLET_SRC}/monero-i2pd.container.in" "${QUADLET_DIR}/monero-i2pd.container"
render_template "${QUADLET_SRC}/monero-monerod.container.in" "${QUADLET_DIR}/monero-monerod.container"

if mining_configured; then
    render_template "${QUADLET_SRC}/monero-p2pool.container.in" "${QUADLET_DIR}/monero-p2pool.container"
    render_template "${QUADLET_SRC}/monero-xmrig.container.in" "${QUADLET_DIR}/monero-xmrig.container"
else
    stop_unit monero-xmrig
    stop_unit monero-p2pool
    rm -f \
        "${QUADLET_DIR}/monero-p2pool.container" \
        "${QUADLET_DIR}/monero-xmrig.container"
fi

systemctl --user daemon-reload

printf 'installed quadlets in %s\n' "$QUADLET_DIR"
printf 'data directory: %s\n' "$DATA_DIR"
printf 'sidechain: %s (p2p port %s)\n' "$SIDECHAIN" "$P2P_PORT"
printf 'xmrig cpus: %s (%s threads, affinity %s)\n' "$CPUSET" "$THREADS" "$CPU_AFFINITY"

if mining_configured; then
    printf 'p2pool and xmrig units are installed.\n'
    printf 'next: scripts/start.sh\n'
else
    printf 'wallet or I2P address is empty, so p2pool and xmrig were not installed.\n'
    printf 'next:\n'
    printf '  scripts/start.sh\n'
    printf '  scripts/show-i2p-address.sh\n'
    printf '  set WALLET and I2P_ADDRESS in config.env, then run scripts/install.sh again\n'
fi
