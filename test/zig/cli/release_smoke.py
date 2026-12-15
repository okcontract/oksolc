#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0
# Copyright (C) 2026 OKcontract Pte. Ltd.
"""Check the installed release, native runner, notices and local build paths."""

import ctypes
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parents[3]
    cli = root / 'zig-out/bin/oksolc'
    library = root / 'zig-out/lib' / ('libsolc.dylib' if sys.platform == 'darwin' else 'libsolc.so')
    heading = re.search(r'^## (\d+\.\d+\.\d+) - ', (root / 'CHANGELOG.md').read_text(), re.MULTILINE)
    if not heading:
        raise ValueError('No release heading in CHANGELOG.md')
    version = heading[1]
    report = json.loads(subprocess.check_output([cli, 'version', '--json']))
    compatibility = f"{report['solidity_version']}+oksolc.{version}"
    if report['version'] != version or report['compatibility_version'] != compatibility:
        raise ValueError(f'Expected oksolc {version} from CHANGELOG.md, got {report}')
    libsolc = ctypes.CDLL(str(library))
    libsolc.solidity_version.restype = ctypes.c_char_p
    if libsolc.solidity_version().decode() != compatibility:
        raise ValueError('libsolc and the CLI report different versions')

    fixture = Path(__file__).with_name('NativeIsolation.t.sol').resolve()
    result = json.loads(subprocess.check_output([
        cli, 'test', '--json', '--no-cache', '--solc-version', '0.8.36',
        '--evm-version', 'osaka', '--fork', 'Osaka', '--match-test', 'testIsolatedCalls', fixture,
    ], cwd=root))
    if not result['passed'] or result['summary']['passed'] != 1:
        raise ValueError(f'Installed native runner failed its isolation test: {result["summary"]}')
    notices = root / 'zig-out/share/licenses/oksolc/okevm'
    for name in ('LICENSE', 'NOTICE', 'third_party/secp256k1/COPYING'):
        if not (notices / name).read_bytes():
            raise ValueError(f'Empty engine notice: {name}')

    paths = [root, (root.parent / 'okevm').resolve(), Path.home()]
    for key in ('ZIG_LOCAL_CACHE_DIR', 'ZIG_GLOBAL_CACHE_DIR', 'RUNNER_TEMP'):
        if os.getenv(key):
            paths.append(Path(os.environ[key]).resolve())
    for artifact in (cli, library):
        data = artifact.read_bytes()
        for path in paths:
            if path != path.parent and os.fsencode(path) + b'/' in data:
                raise ValueError(f'{artifact.name} contains a local build path')
    print(f'Checked oksolc and libsolc {version}, native tests, engine notices and build paths')


if __name__ == '__main__':
    main()
