# Strict Lean 4 verification for OEIS A160324 proof suite (Phases 1-11, 49 modules):
#   - proofs/GaussEureka.lean
#   - proofs/OeisA160324_Target1.lean
#   - proofs/OeisA160324_Quadratic.lean
#   - proofs/OeisA160324_SuperQuadratic.lean
#   - proofs/OeisA160324_SquareDivisors.lean
#   - proofs/LegendreThreeSquares.lean
#   - proofs/OeisA160324_MultiLayer.lean
#   - proofs/CauchyPolygonal.lean
#   - proofs/OeisA160324_EllipsoidAndC3.lean
#   - proofs/OeisA160324_OnePercentDensity.lean
#   - proofs/OeisA160324_M5PositiveDensity.lean
#   - proofs/DicksonRegular2510.lean
#   - proofs/OeisA160324_M4PositiveDensity.lean
#   - proofs/OeisA160324_Conjecture2M5Complete.lean
#   - proofs/OeisA160324_SplitWalkCore.lean
#   - proofs/OeisA160324_SplitWalkW4_S1.lean
#   - proofs/OeisA160324_SplitWalkW4_S2.lean
#   - proofs/OeisA160324_SplitWalkW4_S3.lean
#   - proofs/OeisA160324_SplitWalkW4_S4.lean
#   - proofs/OeisA160324_SplitWalk5713.lean
#   - proofs/OeisA160324_Conjecture2AllLargeM.lean
#   - proofs/RegularForm123.lean
#   - proofs/OeisA160324_Conjecture2M6M7Complete.lean
#   - proofs/RegularForm123_ThreeMulOdd.lean
#   - proofs/OeisA160324_Conjecture2M4Base_S1.lean
#   - proofs/OeisA160324_Conjecture2M4Base_S2.lean
#   - proofs/OeisA160324_Conjecture2M4Base_S3.lean
#   - proofs/OeisA160324_Conjecture2M4Base_S4.lean
#   - proofs/OeisA160324_Conjecture2M4Complete.lean
#
# Modes:
#   Default      : [1/4] forbidden-token scan (all 49) + [2/4-3/4] root `lake build`
#                  (parallel, cached, per-lib -DwarningAsError=true in lakefile.toml)
#                  + [4/4] full 157-theorem `#print axioms` audit.
#   -ChangedOnly : [1/4] forbidden-token scan (all 49) + root `lake build` (cached)
#                  + explicit -DwarningAsError=true recompile of git-modified/specified
#                  modules into proofs/.olean + [4/4] full 157-theorem `#print axioms` audit.
#   -Full        : [1/4] forbidden-token scan (all 49) + upstream target build
#                  + cold sequential compile of all 49 modules to proofs/.olean/*.olean
#                  with -DwarningAsError=true + [4/4] full 157-theorem `#print axioms` audit.

param(
    [switch]$ChangedOnly,
    [switch]$Full,
    [string[]]$Modules = @()
)

$ErrorActionPreference = 'Stop'
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"

$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$rootDir = Split-Path -Parent $scriptDir
$fcDir = Join-Path $rootDir 'formal-conjectures'
$proofsDir = Join-Path $rootDir 'proofs'
$oleanDir = Join-Path $proofsDir '.olean'
$axiomFile = Join-Path $scriptDir 'check_axioms.lean'

$allModules = @(
    'GaussEureka',
    'OeisA160324_Target1',
    'OeisA160324_Quadratic',
    'OeisA160324_SuperQuadratic',
    'OeisA160324_SquareDivisors',
    'LegendreThreeSquares',
    'OeisA160324_MultiLayer',
    'CauchyPolygonal',
    'OeisA160324_EllipsoidAndC3',
    'OeisA160324_OnePercentDensity',
    'OeisA160324_M5PositiveDensity',
    'DicksonRegular2510',
    'OeisA160324_M4PositiveDensity',
    'OeisA160324_Conjecture2M5Complete',
    'OeisA160324_SplitWalkCore',
    'OeisA160324_SplitWalkW4_S1',
    'OeisA160324_SplitWalkW4_S2',
    'OeisA160324_SplitWalkW4_S3',
    'OeisA160324_SplitWalkW4_S4',
    'OeisA160324_SplitWalk5713',
    'OeisA160324_Conjecture2AllLargeM',
    'RegularForm123',
    'OeisA160324_Conjecture2M6M7Complete',
    'RegularForm123_ThreeMulOdd',
    'OeisA160324_Conjecture2M4Base_S1',
    'OeisA160324_Conjecture2M4Base_S2',
    'OeisA160324_Conjecture2M4Base_S3',
    'OeisA160324_Conjecture2M4Base_S4',
    'OeisA160324_Conjecture2M4Complete',
    'OeisA160324_SplitWalk513Core',
    'OeisA160324_SplitWalk513W4_S1',
    'OeisA160324_SplitWalk513W4_S2',
    'OeisA160324_SplitWalk513W4_S3',
    'OeisA160324_SplitWalk513W4_S4',
    'OeisA160324_SplitWalk513W4_S5',
    'OeisA160324_SplitWalk513W4_S6',
    'OeisA160324_SplitWalk513W4_S7',
    'OeisA160324_SplitWalk513W4_S8',
    'OeisA160324_SplitWalk513W4_S9',
    'OeisA160324_SplitWalk513W4_S10',
    'OeisA160324_SplitWalk513W4_S11',
    'OeisA160324_SplitWalk513W4_S12',
    'OeisA160324_SplitWalk513W4_S13',
    'OeisA160324_SplitWalk513WStar',
    'OeisA160324_SplitWalk513_K7',
    'OeisA160324_SplitWalk513_K29',
    'OeisA160324_SplitWalk513_K37',
    'OeisA160324_SplitWalk513_K41',
    'OeisA160324_SplitWalk513_7_29_37_41'
)

function Strip-LeanComments {
    param([string]$Text)
    $sb = New-Object System.Text.StringBuilder
    $i = 0
    $n = $Text.Length
    $depth = 0
    while ($i -lt $n) {
        if ($depth -eq 0 -and $i + 1 -lt $n -and $Text[$i] -eq '-' -and $Text[$i + 1] -eq '-') {
            while ($i -lt $n -and $Text[$i] -ne "`n") { $i++ }
            continue
        }
        if ($i + 1 -lt $n -and $Text[$i] -eq '/' -and $Text[$i + 1] -eq '-') {
            $depth++
            $i += 2
            continue
        }
        if ($depth -gt 0 -and $i + 1 -lt $n -and $Text[$i] -eq '-' -and $Text[$i + 1] -eq '/') {
            $depth--
            $i += 2
            continue
        }
        if ($depth -eq 0) {
            [void]$sb.Append($Text[$i])
        } elseif ($Text[$i] -eq "`n") {
            [void]$sb.Append("`n")
        }
        $i++
    }
    return $sb.ToString()
}

Write-Host '[1/4] Checking all proof modules (comments stripped) for forbidden tokens (sorry, admit, native_decide, decide +native, axiom)...'
$utf8NoBom = New-Object System.Text.UTF8Encoding $false
foreach ($mod in $allModules) {
    $proofFile = Join-Path $proofsDir "$mod.lean"
    if (-not (Test-Path $proofFile)) {
        throw "Proof file not found: $proofFile"
    }
    $codeOnly = Strip-LeanComments ([System.IO.File]::ReadAllText($proofFile, $utf8NoBom))
    $lines = $codeOnly -split "`r?`n"
    $badHits = @()
    for ($ln = 0; $ln -lt $lines.Length; $ln++) {
        if ($lines[$ln] -match '\b(sorry|admit|native_decide|axiom)\b|\bdecide\s*\+native\b') {
            $badHits += "$($ln + 1): $($lines[$ln])"
        }
    }
    if ($badHits.Count -gt 0) {
        $badHits | ForEach-Object { Write-Host "  FORBIDDEN ($mod.lean): $_" }
        throw "Forbidden proof token detected in proofs/$mod.lean"
    }
}
Write-Host "  OK: none found across all $($allModules.Count) modules."

if ($Full) {
    if (-not (Test-Path $oleanDir)) {
        New-Item -ItemType Directory -Path $oleanDir | Out-Null
    }
    Write-Host '[2/4] Ensuring FormalConjectures.OEIS.«160324» is built...'
    Push-Location $fcDir
    try {
        lake build 'FormalConjectures.OEIS.«160324»'
        if ($LASTEXITCODE -ne 0) {
            throw "lake build failed with exit code $LASTEXITCODE"
        }

        Write-Host "[3/4] Cold-compiling all $($allModules.Count) proof modules with -DwarningAsError=true..."
        $oleanPath = (Resolve-Path $oleanDir).Path
        foreach ($mod in $allModules) {
            $src = "..\proofs\$mod.lean"
            $out = "..\proofs\.olean\$mod.olean"
            Write-Host "  Compiling $mod.lean..."
            lake env powershell -NoProfile -Command "`$env:LEAN_PATH = '$oleanPath;' + `$env:LEAN_PATH; lean -DwarningAsError=true -R '..\proofs' -o '$out' '$src'"
            if ($LASTEXITCODE -ne 0) {
                throw "lean check failed for $mod.lean with exit code $LASTEXITCODE"
            }
        }
        Write-Host "  OK: all $($allModules.Count) modules compiled with zero errors and zero warnings."

        if (Test-Path $axiomFile) {
            Write-Host "[4/4] Running #print axioms audit across all $($allModules.Count) modules..."
            $res = lake env powershell -NoProfile -Command "`$env:LEAN_PATH = '$oleanPath;' + `$env:LEAN_PATH; lean '..\scripts\check_axioms.lean'" 2>&1
            $res | ForEach-Object { Write-Host "  $_" }
            if ($LASTEXITCODE -ne 0) {
                throw "axiom audit failed with exit code $LASTEXITCODE"
            }
            $unexpected = $res | Select-String -Pattern 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'
            if ($unexpected) {
                throw "Unexpected axiom detected: $unexpected"
            }
            Write-Host '  OK: axioms audit passed (only standard axioms or none).'
        }
    }
    finally {
        Pop-Location
    }
} else {
    Push-Location $rootDir
    try {
        $targetMods = @()
        if ($Modules.Count -gt 0) {
            $targetMods = $Modules | ForEach-Object { ($_ -replace '^proofs[\\/]', '') -replace '\.lean$', '' }
        } elseif ($ChangedOnly) {
            $changed = @(git diff --name-only HEAD -- 'proofs/*.lean') + @(git ls-files --others --exclude-standard -- 'proofs/*.lean')
            $targetMods = $changed | Where-Object { $_ -and $_ -match '\.lean$' } | ForEach-Object { [System.IO.Path]::GetFileNameWithoutExtension($_) } | Sort-Object -Unique
        }

        Write-Host "[2/4] Building all $($allModules.Count) proof libraries via cached root lake build (per-lib -DwarningAsError=true)..."
        lake build @allModules
        if ($LASTEXITCODE -ne 0) {
            throw "root lake build failed with exit code $LASTEXITCODE"
        }

        if ($ChangedOnly -or $Modules.Count -gt 0) {
            if ($targetMods.Count -eq 0) {
                Write-Host '[3/4] -ChangedOnly: no modified proofs/*.lean modules detected; skipping standalone recompile.'
            } else {
                Write-Host "[3/4] Explicitly checking $($targetMods.Count) changed/specified module(s) with -DwarningAsError=true..."
                foreach ($mod in $targetMods) {
                    $src = "proofs\$mod.lean"
                    Write-Host "  Checking $src..."
                    lake env lean -DwarningAsError=true $src
                    if ($LASTEXITCODE -ne 0) {
                        throw "lean -DwarningAsError=true check failed for $src with exit code $LASTEXITCODE"
                    }
                }
                Write-Host "  OK: $($targetMods.Count) changed/specified module(s) checked with zero errors and zero warnings."
            }
        } else {
            Write-Host "[3/4] All $($allModules.Count) proof libraries enforced -DwarningAsError=true via lakefile.toml."
        }

        if (Test-Path $axiomFile) {
            Write-Host "[4/4] Running #print axioms audit across all $($allModules.Count) modules..."
            $res = lake env lean $axiomFile 2>&1
            $res | ForEach-Object { Write-Host "  $_" }
            if ($LASTEXITCODE -ne 0) {
                throw "axiom audit failed with exit code $LASTEXITCODE"
            }
            $unexpected = $res | Select-String -Pattern 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'
            if ($unexpected) {
                throw "Unexpected axiom detected: $unexpected"
            }
            Write-Host '  OK: axioms audit passed (only standard axioms or none).'
        }
    }
    finally {
        Pop-Location
    }
}

Write-Host 'ALL LEAN CHECKS PASSED.'
