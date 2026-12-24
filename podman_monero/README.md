# Monero, I2P, and Podman

Rootless Podman units for the stack from the Grok web thread: i2pd, a pruned `monerod`, P2Pool over I2P, and XMRig on 2–4 CPUs. Nothing here has been started or installed. The scripts do that when you run them.

The containers share one pod network namespace, so they talk on `127.0.0.1`. The only host port is i2pd's transport, `17684` TCP and UDP. RPC, SOCKS, and stratum stay inside the pod. `monerod` still makes outbound clearnet connections so the chain can sync. P2Pool peer traffic is forced onto I2P.

## What you get

| Piece | Role |
| --- | --- |
| `monero-i2pd` | SOCKS on `127.0.0.1:4447`, a P2Pool server tunnel, and transit for other I2P users |
| `monero-monerod` | Pruned node. Restricted RPC `18089` and ZMQ `18083`, pod-local only |
| `monero-p2pool` | Mini or nano sidechain, `--no-clearnet-p2p` |
| `monero-xmrig` | Stratum at `127.0.0.1:3333`, pinned to a CPU range, idle priority |

Persistent files live under `DATA_DIR` (default `$HOME/monero-stack`): chain data, I2P keys, and P2Pool state. Quadlets are rendered into `~/.config/containers/systemd/`. Putting those files there is what makes user systemd start them on the next login. `systemctl enable` does not apply to Quadlet units.

Images:

- `docker.io/purplei2p/i2pd`
- `ghcr.io/sethforprivacy/simple-monerod`
- `ghcr.io/sethforprivacy/p2pool`
- `docker.io/xmrig/xmrig`

The sethforprivacy images live on GHCR. Their entrypoints are `monerod` and `p2pool`, so the units pass flags only.

## Before you run anything

- Rootless Podman with Quadlet (Podman 4.4 or newer) and cgroup v2.
- A dedicated Monero primary address, 95 characters, starting with `4`. Subaddresses and integrated addresses are rejected. Generate it with the official wallet tools and keep the seed offline. Do not reuse a wallet that holds funds. P2Pool publishes the mining address on the sidechain, and the I2P destination gets linked to it after the first share.
- Disk for a pruned chain, which is tens of gigabytes and still grows.
- A couple of gigabytes of RAM for the RandomX dataset, plus whatever `monerod` uses while it syncs.
- For start at boot, before a graphical login: `loginctl enable-linger "$USER"`.

`THREADS` is 2, 3, or 4. The default CPU set is the first N logical CPUs (`0-3` for 4). Set `CPUSET=28-31` if you would rather pin the last four. The range length must equal `THREADS`.

`SIDECHAIN=mini` uses P2P port 37888. `nano` uses 37890. Main-chain P2Pool is the wrong window for a handful of cores.

## Start

```bash
cd podman_monero
cp config.env.example config.env
# set THREADS / CPUSET / SIDECHAIN if you want; leave WALLET and I2P_ADDRESS empty

scripts/install.sh
scripts/start.sh
scripts/show-i2p-address.sh
```

`install.sh` only writes files and reloads user systemd. `start.sh` starts i2pd and monerod. When the log shows the p2pool tunnel address, put that `.b32.i2p` name and your primary address in `config.env`, then:

```bash
scripts/install.sh
scripts/start.sh
```

The second install adds the P2Pool and XMRig units. `monerod` can still be syncing; P2Pool restarts until RPC answers.

Check progress:

```bash
scripts/status.sh
scripts/logs.sh monerod
scripts/logs.sh p2pool
scripts/logs.sh xmrig
```

P2Pool should show I2P peers and the mini or nano sidechain, and it should not open clearnet P2P. XMRig should show accepted shares against `127.0.0.1:3333`.

## Maintain

```bash
scripts/stop.sh          # stop now; units remain and can start again at login
scripts/update.sh        # podman pull the four images, then restart installed units
scripts/uninstall.sh     # remove units and containers; keep DATA_DIR
```

Delete the data directory only when you mean it. This removes the chain, the I2P key (`p2pool.dat`), and P2Pool state:

```bash
CONFIRM_DELETE=yes scripts/uninstall.sh --delete-data
```

Images stay in local Podman storage after uninstall. Remove them yourself with `podman image rm` if you want them gone.

After you change `config.env`, `config/i2pd.conf`, or a template, run `scripts/install.sh` again and restart. i2pd accepts transit. `bandwidth = 64` and `share = 50` cap that transit at 32 KB/s, about the same amount left for this node's own tunnels. Forward TCP and UDP `17684` to this machine, or the router stays unreachable and will not carry transit. Raise `bandwidth` and keep `share` at 50 if P2Pool's own tunnels starve.

## Limits

This is process, file, and port separation for a desktop, not a VM boundary. Review the images and pin the four `*_IMAGE` lines in `config.env` to digests when you are satisfied. Huge pages are not configured; four threads will hash without them. I2P paths are higher latency than clearnet, which is another reason the mini or nano sidechain is the one in use.
