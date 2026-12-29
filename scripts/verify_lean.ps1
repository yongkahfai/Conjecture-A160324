# Strict Lean 4 verification for OEIS A160324 proof suite (Phases 1-7):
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
# Verifies:
#   1. Zero occurrences of forbidden tokens (sorry, admit, native_decide, decide +native, axiom).
#   2. Upstream target module FormalConjectures.OEIS.«160324» builds.
#   3. All proof modules compile to proofs/.olean/*.olean with -DwarningAsError=true.
#   4. `#print axioms` audit shows only standard axioms (propext, Classical.choice, Quot.sound).

$ErrorActionPreference = 'Stop'
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"

$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$rootDir = Split-Path -Parent $scriptDir
$fcDir = Join-Path $rootDir 'formal-conjectures'
$proofsDir = Join-Path $rootDir 'proofs'
$oleanDir = Join-Path $proofsDir '.olean'
$axiomFile = Join-Path $scriptDir 'check_axioms.lean'

$modules = @(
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
    'OeisA160324_Conjecture2M5Complete'
)

if (-not (Test-Path $oleanDir)) {
    New-Item -ItemType Directory -Path $oleanDir | Out-Null
}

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
foreach ($mod in $modules) {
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
Write-Host "  OK: none found across all $($modules.Count) modules."

Write-Host '[2/4] Ensuring FormalConjectures.OEIS.«160324» is built...'
Push-Location $fcDir
try {
    lake build 'FormalConjectures.OEIS.«160324»'
    if ($LASTEXITCODE -ne 0) {
        throw "lake build failed with exit code $LASTEXITCODE"
    }

    Write-Host '[3/4] Compiling proof modules with -DwarningAsError=true...'
    $oleanPath = (Resolve-Path $oleanDir).Path
    foreach ($mod in $modules) {
        $src = "..\proofs\$mod.lean"
        $out = "..\proofs\.olean\$mod.olean"
        Write-Host "  Compiling $mod.lean..."
        lake env powershell -NoProfile -Command "`$env:LEAN_PATH = '$oleanPath;' + `$env:LEAN_PATH; lean -DwarningAsError=true -R '..\proofs' -o '$out' '$src'"
        if ($LASTEXITCODE -ne 0) {
            throw "lean check failed for $mod.lean with exit code $LASTEXITCODE"
        }
    }
    Write-Host "  OK: all $($modules.Count) modules compiled with zero errors and zero warnings."

    if (Test-Path $axiomFile) {
        Write-Host "[4/4] Running #print axioms audit across all $($modules.Count) modules..."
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

Write-Host 'ALL LEAN CHECKS PASSED.'
