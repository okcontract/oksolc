#!/bin/sh
# SPDX-License-Identifier: GPL-3.0
# Copyright (C) 2026 OKcontract Pte. Ltd.
set -eu

cd "$(dirname "$0")/.."
revision=46b4ab6017bb681c65b568b0d0bc49521a6bc055606bbc963276711e3442ed3f

# Keep existing development checkouts untouched.
if ! mkdir ../okevm; then
    echo "A pinned build needs a fresh sibling directory at ../okevm." >&2
    exit 1
fi
git init --quiet --object-format=sha256 ../okevm
git -C ../okevm fetch --no-tags --depth=1 https://github.com/okcontract/okevm.git "$revision"
git -C ../okevm -c core.autocrlf=false checkout --quiet --detach FETCH_HEAD
test "$(git -C ../okevm rev-parse HEAD)" = "$revision"
