# Installs the `vow` command for Windows from the releases of https://github.com/xnetcat/vow.
#
#   irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex
#
# It downloads the archive for this system and SHA256SUMS, checks the sum, puts `vow.exe` into
# %LOCALAPPDATA%\Programs\Vow and adds that directory to the PATH of the user. It needs no
# administrator. The sums come from the same place as the archive: they catch a broken download,
# not a release that someone has tampered with.
#
#   $env:VOW_VERSION      a tag such as v0.1.0 (default: the latest release)
#   $env:VOW_INSTALL_DIR  where to put `vow.exe`
#   $env:VOW_BASE_URL     where the two files are, instead of the release on GitHub
#   $env:VOW_KEEP_PATH    set to 1, PATH stays as it is
#
# Everything is in a function that the last line calls, so that a script that arrives only in
# part does nothing. It runs in Windows PowerShell 5.1 and in PowerShell 7.

function Install-Vow {
  $ErrorActionPreference = 'Stop'
  # The bar makes downloads in Windows PowerShell many times slower.
  $ProgressPreference = 'SilentlyContinue'

  function Fail([string]$why) { throw "vow install: $why" }

  if ([Environment]::OSVersion.Platform -ne 'Win32NT') { Fail 'this script is for Windows; elsewhere use install.sh' }
  # What the machine is, also where this PowerShell is a program for another one.
  $machine = [Environment]::GetEnvironmentVariable('PROCESSOR_ARCHITECTURE', 'Machine')
  # Windows 11 on ARM64 runs programs for x86-64.
  $emulates = $machine -eq 'ARM64' -and [Environment]::OSVersion.Version.Build -ge 22000
  if ($machine -ne 'AMD64' -and -not $emulates) {
    Fail "there is no release for Windows on $machine; build from source: https://github.com/xnetcat/vow"
  }
  $tar = Join-Path ([Environment]::SystemDirectory) 'tar.exe'
  if (-not (Test-Path -LiteralPath $tar)) { Fail 'needs `tar.exe`, which Windows has since version 1803' }

  $archive = 'vow-x86_64-pc-windows-msvc.tar.gz'
  if ($env:VOW_BASE_URL) {
    $base = $env:VOW_BASE_URL.TrimEnd('/')
  } elseif ($env:VOW_VERSION) {
    $base = "https://github.com/xnetcat/vow/releases/download/$($env:VOW_VERSION)"
  } else {
    $base = 'https://github.com/xnetcat/vow/releases/latest/download'
  }
  $dir = $env:VOW_INSTALL_DIR
  if (-not $dir) {
    $dir = Join-Path ([Environment]::GetFolderPath('LocalApplicationData')) 'Programs\Vow'
  }
  $dir = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($dir)

  # Windows PowerShell on an old .NET would offer only TLS 1.0.
  [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
  # The two directories can have any name, also `[x]` or one with letters that the code page of the system has not. Many commands of
  # PowerShell take the first for a pattern, and `tar.exe` cannot open the second. So files are copied and moved with .NET, and
  # programs start in the directory itself and get only names in it.
  $download = {
    param($name)
    try {
      (New-Object Net.WebClient).DownloadFile("$base/$name", "$work\$name")
    } catch {
      Fail "cannot download $base/$name to ${work}: $($_.Exception.GetBaseException().Message)"
    }
  }
  # Runs a program there, and gives what it said.
  $run = {
    param($where, $program, $arguments)
    $ErrorActionPreference = 'Continue'
    # Stays so if the program does not even start.
    $global:LASTEXITCODE = $null
    Push-Location -LiteralPath $where
    try { (& $program $arguments 2>&1 | ForEach-Object { "$_" }) -join ' ' } finally { Pop-Location }
  }

  $work = Join-Path ([IO.Path]::GetTempPath()) ('vow-install-' + [Guid]::NewGuid().ToString('N'))
  $null = [IO.Directory]::CreateDirectory($work)
  $staged = $null
  try {
    & $download 'SHA256SUMS'
    $want = $null
    foreach ($line in Get-Content -LiteralPath "$work\SHA256SUMS") {
      if ($line -match '^([0-9a-fA-F]{64}) [ *](.+)$' -and $Matches[2] -ceq $archive) { $want = $Matches[1] }
    }
    if (-not $want) { Fail "this release has no $archive; build from source: https://github.com/xnetcat/vow" }
    & $download $archive
    $have = (Get-FileHash -Algorithm SHA256 -LiteralPath "$work\$archive").Hash
    if ($have -ne $want) { Fail "the checksum of $archive is $($have.ToLower()), not $($want.ToLower()); nothing was installed" }

    $said = & $run $work $tar @('-xzf', $archive, 'vow.exe')
    if ($LASTEXITCODE -ne 0 -or -not (Test-Path -LiteralPath "$work\vow.exe" -PathType Leaf)) {
      Fail "cannot unpack ``vow.exe`` from $archive in ${work}: tar.exe ended with the status $LASTEXITCODE and said: $said"
    }

    $null = [IO.Directory]::CreateDirectory($dir)
    $to = Join-Path $dir 'vow.exe'
    if (Test-Path -LiteralPath $to -PathType Container) { Fail "$to is a directory" }
    # Copied next to the target first and then renamed: an install that is interrupted never leaves half of a file.
    $name = '.vow-' + [Guid]::NewGuid().ToString('N') + '.exe'
    $staged = Join-Path $dir $name
    [IO.File]::Copy("$work\vow.exe", $staged)
    $said = & $run $dir ".\$name" @('--version')
    if ($LASTEXITCODE -ne 0) { Fail "the downloaded ``vow.exe`` does not run on this system: $said" }
    # A `vow` that is running can be renamed but not replaced; the next install removes it.
    Get-ChildItem -LiteralPath $dir -Filter '.vow-*.old' -Force | Remove-Item -Force -ErrorAction SilentlyContinue
    $old = $null
    if (Test-Path -LiteralPath $to) {
      $old = Join-Path $dir (".vow-" + [Guid]::NewGuid().ToString('N') + '.old')
      [IO.File]::Move($to, $old)
    }
    try {
      [IO.File]::Move($staged, $to)
    } catch {
      if ($old) { [IO.File]::Move($old, $to) }
      throw
    }
    $staged = $null
    if ($old) { Remove-Item -LiteralPath $old -Force -ErrorAction SilentlyContinue }
  } finally {
    Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
    if ($staged) { Remove-Item -LiteralPath $staged -Force -ErrorAction SilentlyContinue }
  }
  Write-Output "installed $to"

  $has = { param($path) @("$path" -split ';' | ForEach-Object { $_.TrimEnd('\') }) -contains $dir.TrimEnd('\') }
  if (& $has $env:Path) { return }
  if ($env:VOW_KEEP_PATH -eq '1') {
    Write-Output "note: $dir is not in PATH"
    return
  }
  # Read and written as it is: names such as %USERPROFILE% in it stay names.
  $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment', $true)
  try {
    $path = [string]$key.GetValue('Path', '', 'DoNotExpandEnvironmentNames')
    if (-not (& $has $path)) {
      $new = if ($path) { $path.TrimEnd(';') + ';' + $dir } else { $dir }
      $key.SetValue('Path', $new, 'ExpandString')
      # Setting a variable tells the programs that run about the change, which the registry alone does not.
      [Environment]::SetEnvironmentVariable('VOW_INSTALL_TELLS', $null, 'User')
      Write-Output "added $dir to your PATH; new terminals have it"
    }
  } finally {
    $key.Dispose()
  }
  $env:Path = $env:Path.TrimEnd(';') + ';' + $dir
}

Install-Vow
