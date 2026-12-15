#!/bin/sh
# SPDX-License-Identifier: GPL-3.0
# Copyright (C) 2026 OKcontract Pte. Ltd.
set -eu

cd "$(dirname "$0")/.."
# Use the same revision as the release package for the standalone integration tests.
revision=$(sed -n 's|.*"https://github.com/okcontract/okevm/archive/\([0-9a-f]\{64\}\)\.tar\.gz".*|\1|p' build.zig.zon)
if [ "${#revision}" -ne 64 ]; then
    echo "Expected one pinned okevm revision in build.zig.zon." >&2
    exit 1
fi

# Keep existing development checkouts untouched.
if ! mkdir ../okevm; then
    echo "A pinned build needs a fresh sibling directory at ../okevm." >&2
    exit 1
fi
git init --quiet --object-format=sha256 ../okevm
git -C ../okevm fetch --no-tags --depth=1 https://github.com/okcontract/okevm.git "$revision"
git -C ../okevm -c core.autocrlf=false checkout --quiet --detach FETCH_HEAD
test "$(git -C ../okevm rev-parse HEAD)" = "$revision"
