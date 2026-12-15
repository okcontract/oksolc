#!/bin/sh
# SPDX-License-Identifier: GPL-3.0
# Copyright (C) 2026 OKcontract Pte. Ltd.
set -eu

cd "$(dirname "$0")/.."
revision=a8d1413d87532c89baba922760fa192b2f7d41eedc4b45018237675211e2b2ce

# Keep existing development checkouts untouched.
if ! mkdir ../okevm; then
    echo "A pinned build needs a fresh sibling directory at ../okevm." >&2
    exit 1
fi
git init --quiet --object-format=sha256 ../okevm
git -C ../okevm fetch --no-tags --depth=1 https://github.com/okcontract/okevm.git "$revision"
git -C ../okevm -c core.autocrlf=false checkout --quiet --detach FETCH_HEAD
test "$(git -C ../okevm rev-parse HEAD)" = "$revision"
