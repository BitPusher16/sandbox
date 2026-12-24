# Sourced by the other scripts. Do not run this file directly.

if [[ "${BASH_SOURCE[0]}" == "$0" ]]; then
    printf 'source this file; do not run it\n' >&2
    exit 1
fi

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CONFIG_FILE="${ROOT}/config.env"
QUADLET_SRC="${ROOT}/quadlet"
QUADLET_DIR="${XDG_CONFIG_HOME:-${HOME}/.config}/containers/systemd"

CORE_UNITS=(monero-stack-pod monero-i2pd monero-monerod)
MINER_UNITS=(monero-p2pool monero-xmrig)

die() {
    printf 'error: %s\n' "$*" >&2
    exit 1
}

load_config() {
    [[ -f "$CONFIG_FILE" ]] || die "missing ${CONFIG_FILE}. Copy config.env.example to config.env first."

    # Drop inherited values so a previous shell, or the environment, cannot override config.env.
    WALLET=
    I2P_ADDRESS=
    CPUSET=
    DATA_DIR=
    THREADS=
    SIDECHAIN=
    I2PD_IMAGE=
    MONEROD_IMAGE=
    P2POOL_IMAGE=
    XMRIG_IMAGE=
    # shellcheck disable=SC1090
    source "$CONFIG_FILE"

    DATA_DIR="${DATA_DIR:-${HOME}/monero-stack}"
    THREADS="${THREADS:-4}"
    SIDECHAIN="${SIDECHAIN:-mini}"
    CPUSET="${CPUSET:-}"
    WALLET="${WALLET:-}"
    I2P_ADDRESS="${I2P_ADDRESS:-}"
    I2PD_IMAGE="${I2PD_IMAGE:-docker.io/purplei2p/i2pd:latest}"
    MONEROD_IMAGE="${MONEROD_IMAGE:-ghcr.io/sethforprivacy/simple-monerod:latest}"
    P2POOL_IMAGE="${P2POOL_IMAGE:-ghcr.io/sethforprivacy/p2pool:latest}"
    XMRIG_IMAGE="${XMRIG_IMAGE:-docker.io/xmrig/xmrig:latest}"

    [[ "$DATA_DIR" == /* ]] || die "DATA_DIR must be an absolute path"
    [[ "$DATA_DIR" =~ ^/[-A-Za-z0-9._/]+$ ]] || die "DATA_DIR may contain only letters, numbers, and . _ - /"
    [[ "$THREADS" =~ ^[234]$ ]] || die "THREADS must be 2, 3, or 4"

    case "$SIDECHAIN" in
        mini)
            P2P_PORT=37888
            SIDECHAIN_FLAG=--mini
            ;;
        nano)
            P2P_PORT=37890
            SIDECHAIN_FLAG=--nano
            ;;
        *)
            die "SIDECHAIN must be mini or nano"
            ;;
    esac

    if [[ -z "$CPUSET" ]]; then
        CPUSET="0-$((THREADS - 1))"
    fi
    [[ "$CPUSET" =~ ^([0-9]+)-([0-9]+)$ ]] || die "CPUSET must be a contiguous range such as 0-3"
    local start="${BASH_REMATCH[1]}"
    local end="${BASH_REMATCH[2]}"
    local count=$((end - start + 1))
    [[ "$count" -eq "$THREADS" ]] || die "CPUSET ${CPUSET} covers ${count} cpus; THREADS is ${THREADS}"
    [[ "$end" -le 63 ]] || die "CPUSET end must be 63 or lower"

    local mask=0
    local i
    for ((i = start; i <= end; i++)); do
        mask=$((mask | (1 << i)))
    done
    CPU_AFFINITY="$(printf '0x%X' "$mask")"

    local img
    for img in "$I2PD_IMAGE" "$MONEROD_IMAGE" "$P2POOL_IMAGE" "$XMRIG_IMAGE"; do
        [[ "$img" =~ ^[A-Za-z0-9][A-Za-z0-9._:/-]*$ ]] || die "bad image reference: ${img}"
    done

    if [[ -n "$WALLET" ]]; then
        [[ "$WALLET" =~ ^4[1-9A-HJ-NP-Za-km-z]{94}$ ]] || die "WALLET must be a 95-character primary address starting with 4"
    fi
    if [[ -n "$I2P_ADDRESS" ]]; then
        [[ "$I2P_ADDRESS" =~ ^[a-z2-7]{52}\.b32\.i2p$ ]] || die "I2P_ADDRESS must be a lowercase .b32.i2p address"
    fi
}

mining_configured() {
    [[ -n "$WALLET" && -n "$I2P_ADDRESS" ]]
}

render_template() {
    local src="$1"
    local dest="$2"
    sed \
        -e "s|__DATA_DIR__|${DATA_DIR}|g" \
        -e "s|__I2PD_IMAGE__|${I2PD_IMAGE}|g" \
        -e "s|__MONEROD_IMAGE__|${MONEROD_IMAGE}|g" \
        -e "s|__P2POOL_IMAGE__|${P2POOL_IMAGE}|g" \
        -e "s|__XMRIG_IMAGE__|${XMRIG_IMAGE}|g" \
        -e "s|__WALLET__|${WALLET}|g" \
        -e "s|__I2P_ADDRESS__|${I2P_ADDRESS}|g" \
        -e "s|__THREADS__|${THREADS}|g" \
        -e "s|__CPUSET__|${CPUSET}|g" \
        -e "s|__CPU_AFFINITY__|${CPU_AFFINITY}|g" \
        -e "s|__P2P_PORT__|${P2P_PORT}|g" \
        -e "s|__SIDECHAIN_FLAG__|${SIDECHAIN_FLAG}|g" \
        "$src" >"$dest"
}

stop_unit() {
    local unit="$1"
    systemctl --user stop "${unit}.service" >/dev/null 2>&1 || true
}

warn_linger() {
    local linger
    linger="$(loginctl show-user "$USER" -p Linger --value 2>/dev/null || true)"
    if [[ "$linger" != "yes" ]]; then
        printf 'note: lingering is off, so these units stop when your login session ends.\n'
        printf '      For boot start before graphical login: loginctl enable-linger %s\n' "$USER"
    fi
}
