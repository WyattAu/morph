#!/usr/bin/env bash
# proof-loop.sh [file-or-target] [timeout-seconds]
#
# The hosting01 proof loop, codified from the block-arm sessions:
# scp the source, run the Lean build DETACHED, wait for its EXIT
# marker, print the errors. Never blocks a session on a dropped ssh.
#
# Usage:
#   scripts/proof-loop.sh Morph/StoreEval.lean          # lake env lean on a file
#   scripts/proof-loop.sh Morph.Proofs.Memory.Agree     # lake build a target
#   scripts/proof-loop.sh Morph/StoreEval.lean 300      # custom timeout
#
# Environment:
#   HOSTING01_KEY   ssh key (default: the fleet's hosting01 deploy key)
#   HOSTING01_HOST  ssh host (default: root@192.168.0.120)
#   MORPH_REMOTE    remote checkout (default: /root/src/github.com/WyattAu/morph)
#
# PITFALLS THIS ENCODES (each cost a session):
# - the ssh identity agent dies on server restart -> always pass -i and
#   IdentityAgent=none
# - piping the build through timeout/grep swallows the exit code ->
#   the command is never piped; the EXIT marker is written by the shell
# - a build that "hangs" may be a stale-olean dependency rebuild ->
#   lake build TARGET (not lake env lean) when dependencies matter
# - a lean-direct error format is FILE:LINE: error:, lake's is
#   error: FILE:LINE -> match ': error' not '^error'
# - elaboration is not always deterministic -> rerun once before
#   diagnosing a failure
set -u
TARGET="${1:?usage: proof-loop.sh <file-or-target> [timeout]}"
LIMIT="${2:-900}"
KEY="${HOSTING01_KEY:-$HOME/.config/opencode/keys/hosting01-deploy-ed25519}"
HOST="${HOSTING01_HOST:-root@192.168.0.120}"
REMOTE="${MORPH_REMOTE:-/root/src/github.com/WyattAu/morph}"
SSH=(ssh -o IdentityAgent=none -o ControlMaster=no -o ControlPath=none -i "$KEY")

if [[ "$TARGET" == *.lean ]]; then
  SCP=(scp -o IdentityAgent=none -i "$KEY")
  "${SCP[@]}" -q "$TARGET" "$HOST:$REMOTE/$TARGET" || { echo "scp failed"; exit 1; }
  CMD="lake env lean $TARGET"
else
  CMD="lake build $TARGET"
fi

LOG="/tmp/proof-loop.$$.log"
"${SSH[@]}" "$HOST" "cd $REMOTE && export PATH=/root/.elan/bin:\$PATH && rm -f $LOG && setsid nohup sh -c '$CMD > $LOG 2>&1; echo EXIT=\$? >> $LOG' > /dev/null 2>&1 &" || { echo "ssh failed"; exit 1; }
echo "detached: $CMD (log: $HOST:$LOG)"

# wait for the EXIT marker, bounded
"${SSH[@]}" "$HOST" "timeout $LIMIT sh -c 'while ! grep -q EXIT $LOG 2>/dev/null; do sleep 5; done'" \
  || { echo "TIMEOUT after ${LIMIT}s"; exit 124; }

"${SSH[@]}" "$HOST" "grep -v '^trace:' $LOG | grep -E ': error|EXIT' | head -20"
EXIT_LINE=$("${SSH[@]}" "$HOST" "tail -1 $LOG")
echo "$EXIT_LINE"
[[ "$EXIT_LINE" == "EXIT=0" ]] && exit 0 || exit 1
