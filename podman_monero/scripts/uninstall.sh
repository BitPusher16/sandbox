#!/usr/bin/env bash
# Remove the quadlets and stop the containers.
# Data is kept unless you pass --delete-data and set CONFIRM_DELETE=yes.
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

delete_data=0
if [[ "${1:-}" == "--delete-data" ]]; then
    delete_data=1
elif [[ -n "${1:-}" ]]; then
    die "usage: uninstall.sh [--delete-data]"
fi

for unit in monero-xmrig monero-p2pool monero-monerod monero-i2pd monero-stack-pod; do
    stop_unit "$unit"
done

rm -f \
    "${QUADLET_DIR}/monero-stack.pod" \
    "${QUADLET_DIR}/monero-i2pd.container" \
    "${QUADLET_DIR}/monero-monerod.container" \
    "${QUADLET_DIR}/monero-p2pool.container" \
    "${QUADLET_DIR}/monero-xmrig.container"

systemctl --user daemon-reload

podman pod rm -f monero-stack >/dev/null 2>&1 || true
podman rm -f monero-i2pd monero-monerod monero-p2pool monero-xmrig >/dev/null 2>&1 || true

printf 'removed quadlets from %s\n' "$QUADLET_DIR"
printf 'images were left in local podman storage\n'

if [[ "$delete_data" -eq 0 ]]; then
    printf 'kept data in %s\n' "$DATA_DIR"
    printf 'to delete it: CONFIRM_DELETE=yes scripts/uninstall.sh --delete-data\n'
    exit 0
fi

[[ "${CONFIRM_DELETE:-}" == "yes" ]] || die "refusing to delete ${DATA_DIR}. Re-run with CONFIRM_DELETE=yes."

# Leading slash produces an empty first field: /home/fj/monero-stack has 4 fields.
IFS=/ read -r -a parts <<<"$DATA_DIR"
[[ "${#parts[@]}" -ge 4 ]] || die "refusing to delete ${DATA_DIR}"
[[ "$DATA_DIR" != "$HOME" ]] || die "refusing to delete the home directory"

rm -rf "$DATA_DIR"
printf 'deleted %s\n' "$DATA_DIR"
