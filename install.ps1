# Installs the `vow` command for Windows from the releases of https://github.com/xnetcat/vow.
#
#   irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex
#
# It downloads the archive for this system and SHA256SUMS, checks the sum, puts `vow.exe` into
# %LOCALAPPDATA%\Programs\Vow and adds that directory to the PATH of the user. It needs no
# administrator. The sums come from the same place as the archive: they catch a broken download,
# not a release that someone has tampered with.
#
#   $env:VOW_VERSION      a tag such as v0.3.1 (default: the latest release)
#   $env:VOW_INSTALL_DIR  where to put `vow.exe`
#   $env:VOW_BASE_URL     where the two files are, instead of the release on GitHub
#   $env:VOW_KEEP_PATH    set to 1, PATH stays as it is
#   $env:VOW_TOOLS        set to 1, the tools that are written in Vow come with it: vgrep, vjq and the others of apps/.
#                         A program of another origin that has the name of one stays. `force` replaces it, too.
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
  if ($machine -notin 'AMD64', 'ARM64') {
    Fail "there is no release for Windows on $machine; build from source: https://github.com/xnetcat/vow"
  }
  $tar = Join-Path ([Environment]::SystemDirectory) 'tar.exe'
  if (-not (Test-Path -LiteralPath $tar)) { Fail 'needs `tar.exe`, which Windows has since version 1803' }

  $target = 'x86_64-pc-windows-msvc'
  $with = "$($env:VOW_TOOLS)"
  if ($with -and $with -notin '1', 'force') { Fail "VOW_TOOLS is $with, and only 1 and force mean something" }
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
    $sums = @{}
    foreach ($line in Get-Content -LiteralPath "$work\SHA256SUMS") {
      if ($line -match '^([0-9a-fA-F]{64}) [ *](.+)$') { $sums[$Matches[2]] = $Matches[1] }
    }
    # Up to 0.3.1 a release has nothing for ARM64, where Windows 11 runs programs for x86-64.
    $emulates = [Environment]::OSVersion.Version.Build -ge 22000
    if ($machine -eq 'ARM64' -and ($sums['vow-aarch64-pc-windows-msvc.tar.gz'] -or -not $emulates)) {
      $target = 'aarch64-pc-windows-msvc'
    }
    # Downloads an archive, checks its sum and unpacks it into a directory of its own.
    $fetch = {
      param($archive, $into)
      $want = $sums[$archive]
      if (-not $want) { Fail "this release has no $archive; build from source: https://github.com/xnetcat/vow" }
      & $download $archive
      $have = (Get-FileHash -Algorithm SHA256 -LiteralPath "$work\$archive").Hash
      if ($have -ne $want) { Fail "the checksum of $archive is $($have.ToLower()), not $($want.ToLower()); nothing was installed" }
      $null = [IO.Directory]::CreateDirectory("$work\$into")
      $said = & $run $work $tar @('-xzf', $archive, '-C', $into)
      if ($LASTEXITCODE -ne 0) { Fail "cannot unpack $archive in ${work}: tar.exe ended with the status $LASTEXITCODE and said: $said" }
    }
    # Both are there and right before anything is installed.
    & $fetch "vow-$target.tar.gz" 'vow'
    if ($with) { & $fetch "vow-tools-$target.tar.gz" 'tools' }

    $null = [IO.Directory]::CreateDirectory($dir)
    # Copied next to their places and tried there before the first one is replaced, and then renamed: an install that is
    # interrupted never leaves half of a file.
    $staged = Join-Path $dir ('.vow-' + [Guid]::NewGuid().ToString('N'))
    $null = [IO.Directory]::CreateDirectory($staged)
    $stage = {
      param($from, $try)
      $name = Split-Path -Leaf $from
      if (-not (Test-Path -LiteralPath $from -PathType Leaf)) { Fail "the archive does not hold the file ``$name``" }
      if (Test-Path -LiteralPath (Join-Path $dir $name) -PathType Container) { Fail "$(Join-Path $dir $name) is a directory" }
      [IO.File]::Copy($from, (Join-Path $staged $name))
      $said = & $run $staged ".\$name" @($try)
      if ($LASTEXITCODE -ne 0) { Fail "the downloaded ``$name`` does not run on this system: $said" }
    }
    # A program that is running can be renamed but not replaced; the next install removes it.
    Get-ChildItem -LiteralPath $dir -Filter '.vow-*.old' -Force | Remove-Item -Force -ErrorAction SilentlyContinue
    # The new program was running a moment ago, and Windows or a virus scanner can still have it open.
    $move = {
      param($from, $into)
      for ($i = 0; $true; $i++) {
        try {
          [IO.File]::Move($from, $into)
          return
        } catch {
          if ($i -ge 50) { throw }
        }
        Start-Sleep -Milliseconds 100
      }
    }
    $put = {
      param($name)
      $to = Join-Path $dir $name
      $old = $null
      if (Test-Path -LiteralPath $to) {
        $old = Join-Path $dir ('.vow-' + [Guid]::NewGuid().ToString('N') + '.old')
        & $move $to $old
      }
      try {
        & $move (Join-Path $staged $name) $to
      } catch {
        if ($old) { & $move $old $to }
        throw
      }
      if ($old) { Remove-Item -LiteralPath $old -Force -ErrorAction SilentlyContinue }
    }

    & $stage "$work\vow\vow.exe" '--version'
    # The sums of the tools that this script has installed, as in SHA256SUMS. Any other program is somebody else's.
    $list = '.vow-tools'
    $known = @()
    if (Test-Path -LiteralPath (Join-Path $dir $list) -PathType Leaf) { $known = @(Get-Content -LiteralPath (Join-Path $dir $list)) }
    $sum = { param($at) (Get-FileHash -Algorithm SHA256 -LiteralPath $at).Hash.ToLower() + '  ' + (Split-Path -Leaf $at) }
    $tools = @()
    $left = @()
    if ($with) {
      foreach ($tool in @(Get-ChildItem -LiteralPath "$work\tools" -Filter '*.exe' | Sort-Object Name)) {
        & $stage $tool.FullName '--help'
        $there = Join-Path $dir $tool.Name
        if ($with -ne 'force' -and (Test-Path -LiteralPath $there) -and $known -cnotcontains (& $sum $there)) {
          $left += $tool.Name
        } else {
          $tools += $tool.Name
        }
      }
      if ($tools.Count + $left.Count -eq 0) { Fail 'the archive holds no tools; nothing was installed' }
      $new = @($tools | ForEach-Object { & $sum (Join-Path $staged $_) })
      $new += @($known | Where-Object { $tools -cnotcontains ($_ -replace '^\S+  ', '') })
      Set-Content -LiteralPath (Join-Path $staged $list) -Value $new -Encoding ascii
    }
    & $put 'vow.exe'
    Write-Output "installed $(Join-Path $dir 'vow.exe')"
    if ($with) {
      # The list first: a tool that is not replaced after all is only taken for one of somebody else.
      & $put $list
      foreach ($name in $tools) { & $put $name }
      if ($tools) { Write-Output "installed $($tools -join ' ') in $dir" }
      foreach ($name in $left) {
        Write-Output "left $(Join-Path $dir $name) as it is: this script did not install it; VOW_TOOLS=force replaces it"
      }
    }
  } finally {
    Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
    if ($staged) { Remove-Item -LiteralPath $staged -Recurse -Force -ErrorAction SilentlyContinue }
  }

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
