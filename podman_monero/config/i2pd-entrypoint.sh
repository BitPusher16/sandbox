#!/bin/sh
# Runs as root inside the i2pd image, then drops to the i2pd user.
# The image entrypoint is replaced so a host directory can hold the keys.
set -eu

DATA_DIR="${DATA_DIR:-/home/i2pd/data}"
mkdir -p "$DATA_DIR"

cp /monero-config/i2pd.conf "$DATA_DIR/i2pd.conf"
cp /monero-config/tunnels.conf "$DATA_DIR/tunnels.conf"

if [ -d /i2pd_certificates ]; then
    ln -sfn /i2pd_certificates "$DATA_DIR/certificates"
fi

chown -R i2pd:nobody "$DATA_DIR"

args="--datadir=$DATA_DIR --conf=$DATA_DIR/i2pd.conf --tunconf=$DATA_DIR/tunnels.conf"

# Alpine's i2pd account has no login shell. -s overrides that.
if su -s /bin/sh i2pd -c "true"; then
    exec su -s /bin/sh i2pd -c "exec /usr/local/bin/i2pd $args"
fi

echo "su to i2pd failed; running i2pd as root inside the container" >&2
exec /usr/local/bin/i2pd $args
