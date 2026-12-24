#!/usr/bin/env bash
set -euo pipefail

source "$(dirname "$0")/common.sh"
load_config

systemctl --user --no-pager --lines=15 status \
    monero-stack-pod.service \
    monero-i2pd.service \
    monero-monerod.service \
    monero-p2pool.service \
    monero-xmrig.service || true

printf '\n'
podman pod ps --filter name=monero-stack || true
printf '\n'
podman ps -a --filter pod=monero-stack \
    --format 'table {{.Names}}\t{{.Status}}\t{{.Image}}' || true
