#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd -P)"
CERT_DIR="$(cd "$SCRIPT_DIR/../certificates" && pwd -P)"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

node "$SCRIPT_DIR/verify-k1.js" > "$tmp/k1.txt"
node "$SCRIPT_DIR/verify-z3a-core.js" > "$tmp/k2-core.json"
node "$SCRIPT_DIR/verify-k2-root-separation.js" > "$tmp/k2-root.json"
node "$SCRIPT_DIR/verify-relative-core.js" > "$tmp/relative-core.json"
node "$SCRIPT_DIR/verify-signed-surface-sewing.js" > "$tmp/surface.json"

for f in k1.txt k2-core.json k2-root.json relative-core.json surface.json; do
  cmp "$CERT_DIR/$f" "$tmp/$f"
  echo "Exact replay: $f"
done

CERT_DIR="$CERT_DIR" node <<'JS'
const assert = require('node:assert/strict');
const path = require('node:path');
const certDir = process.env.CERT_DIR;
const radius = require(path.join(certDir, 'k2-core.json'));
const root = require(path.join(certDir, 'k2-root.json'));
const rel = require(path.join(certDir, 'relative-core.json'));
const surface = require(path.join(certDir, 'surface.json'));

assert(radius.closed && radius.layerCounts.length === 6);
assert.deepEqual(radius.terminal, [3, 4, 8, 0, 6, 15]);
assert.deepEqual(radius.cycles, []);

assert(root.closed && root.layerCounts.length === 2);
assert.notEqual(root.O, root.D0);
assert(!root.paths.positive.found && !root.paths.negative.found);

for (const [k, v, e, t] of [[3, 11, 37, 23], [4, 13, 43, 26]]) {
  assert(rel[k].closed);
  const end = rel[k].trace.at(-1);
  assert.deepEqual([end.verts, end.edges, end.tri], [v, e, t]);
  assert.equal(new Set(rel[k].terminals.map(x => JSON.stringify(x))).size, 2 * (k + 1));
}

assert.deepEqual(surface.pre, [8, 8, 8]);
assert.equal(surface.post.length, 1);
assert.equal(new Set(surface.post[0]).size, 24);
console.log('All recorded finite properties checked.');
JS
