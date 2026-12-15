#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0
# Copyright (C) 2026 OKcontract Pte. Ltd.

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    cli = str(Path(sys.argv[1]).resolve())
    version, build_identity = sys.argv[2:]
    compatibility = f'0.8.39+oksolc.{version}'
    with tempfile.TemporaryDirectory(prefix='oksolc-version-') as directory:
        root = Path(directory)
        config = root / 'config' / 'oksolc'
        config.mkdir(parents=True)
        # Version inspection must work even if compiler startup would fail.
        (config / 'config.toml').write_text('invalid toml [')
        env = dict(os.environ, XDG_CONFIG_HOME=str(root / 'config'),
                   XDG_CACHE_HOME=str(root / 'cache'))

        def command(*args, success=True, input_text=None):
            result = subprocess.run([cli, *args], cwd=root, env=env,
                                    input=input_text, capture_output=True, text=True,
                                    timeout=30)
            if success:
                assert result.returncode == 0, result.stderr
                assert not result.stderr, result.stderr
            else:
                assert result.returncode != 0, result.stdout
                assert not result.stdout, result.stdout
            return result.stdout

        assert command('version') == f'oksolc {version} (Solidity 0.8.39)\n'
        output = command('--version')
        assert output == ('oksolc, a solidity compiler commandline interface\n'
                          f'Version: {compatibility}\n')
        # Foundry parses the final nonempty line as the Solidity SemVer.
        assert output.strip().splitlines()[-1] == f'Version: {compatibility}'
        assert json.loads(command('version', '--json')) == {
            'version': version,
            'solidity_version': '0.8.39',
            'compatibility_version': compatibility,
            'build_identity': build_identity or None,
        }
        help_text = command('version', '--help')
        assert 'usage: oksolc version [--json]' in help_text
        assert '--json' in help_text
        for target in ('0.8.36', '0.8.37', '0.8.38', '0.8.39'):
            assert command('--solc-version', target, '--version').endswith(
                f'Version: {target}+oksolc.{version}\n')
            assert json.loads(command('version', '--solc-version', target, '--json'))[
                'solidity_version'] == target
        command('--solc-version', '0.8.35', '--version', success=False)
        command('version', '--unknown', success=False)
        command('version', 'extra', success=False)
        command('--version', '--json', success=False)
        command('--version', 'version', success=False)
        assert not (root / 'cache').exists()

        (config / 'config.toml').unlink()
        request = json.dumps({
            'language': 'Solidity',
            'sources': {'C.sol': {'content': '// SPDX-License-Identifier: UNLICENSED\npragma solidity 0.8.39; contract C {} contract D {} contract E {}'}},
            'settings': {'viaIR': True, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        })
        selected = command('--standard-json', '--no-cache', '--solc-version', '0.8.39',
                           input_text=request)
        assert command('--standard-json', '--no-cache', input_text=request) == selected
        compiled = json.loads(selected)
        assert compiled['contracts']['C.sol']['C']['evm']['bytecode']['object']
        # Forge passes both paths even when the project has no lib directory.
        project = root.resolve()
        missing = project / 'lib'
        forge_args = ('--allow-paths', f'{project},{missing}', '--base-path', str(project), '--standard-json')
        assert command(*forge_args, '--no-cache', input_text=request) == selected
        assert not missing.exists()
        command(*forge_args, '--include-path', str(missing), '--no-cache', input_text=request, success=False)
        command('--standard-json', '--base-path', str(missing), '--no-cache', input_text=request, success=False)
        assert command('standard-json', '--no-cache', '--solc-version', '0.8.39',
                       '--parallel', '--jobs', '6', '-', input_text=request) == selected
        for args in (('--jobs', '1'), ('--adaptive',), ('--adaptive', '--jobs', '3')):
            assert command('standard-json', '--no-cache', *args, '-', input_text=request) == selected
        (root / 'oksolc.toml').write_text('adaptive = true\njobs = 4\n')
        assert command(*forge_args, '--no-cache', input_text=request) == selected


if __name__ == '__main__':
    main()
