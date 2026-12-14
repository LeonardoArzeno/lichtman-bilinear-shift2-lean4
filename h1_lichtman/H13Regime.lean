/-
# O regime dos parâmetros em L = ln x   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: as escolhas dos
  parâmetros da Prop. 9.1 como funções de L e a lista das desigualdades em L que a montagem usa.

DEFINIÇÕES
  * `Rg.nA jj L = ⌊L^{jj}⌋`, `Rg.R L = ⌊L^{1/2}⌋`, `Rg.r0 α L = ⌊L^{(1−α)/2}⌋`,
    `Rg.κ δ' L = e^{δ'L/200}`, `Rg.G γ₀ L = e^{L^{γ₀}}`, `Rg.E β jj k L = ⌈2L^β·k·nA/ln 2⌉ + 1`.
  * `Rg.CB`, `Rg.E1`, `Rg.Fcb`, `Rg.Qb`, `Rg.epsb`, `Rg.Nbb`, `Rg.Omb` : as cotas, só em L, de
    Cbloco/Y, E₁, Fc, Q, εb, Nb e Ω.
  * `Regime α β ζ δ' C A A₀ A₁ c₂ jj γ₀ C₁ k L` : a conjunção das desigualdades em L usadas no
    teorema da escala fixa (13 ≤ L, 100 ≤ L^α, as cotas de ε = L^{−(4A₁+8)}, Γ = L^{c₂}, τ, e as
    três parcelas ≤ L^{−A}/3).

O QUE ESTÁ PROVADO
  * nada (só definições).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * as desigualdades de `Regime` são verificadas para L grande no arquivo do regime assintótico.
-/
import H13Partes
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace Rg

/-- `nA = ⌊L^jj⌋`. -/
noncomputable def nA (jj L : ℝ) : ℕ := ⌊L ^ jj⌋₊
/-- `R = ⌊L^{1/2}⌋`. -/
noncomputable def R (L : ℝ) : ℕ := ⌊L ^ (1 / 2 : ℝ)⌋₊
/-- `r₀ = ⌊L^{(1−α)/2}⌋`. -/
noncomputable def r0 (α L : ℝ) : ℕ := ⌊L ^ ((1 - α) / 2)⌋₊
/-- `κ = e^{δ'L/200}`. -/
noncomputable def κ (δ' L : ℝ) : ℝ := Real.exp (δ' * L / 200)
/-- `G = e^{L^{γ₀}}`. -/
noncomputable def G (γ₀ L : ℝ) : ℝ := Real.exp (L ^ γ₀)

end Rg


namespace Rg

/-- `E = ⌈2L^β·k·nA/ln 2⌉ + 1`. -/
noncomputable def E (β jj : ℝ) (k : ℕ) (L : ℝ) : ℕ :=
  ⌈2 * L ^ β * ((k : ℝ) * (nA jj L : ℝ)) / Real.log 2⌉₊ + 1

/-- A cota de Cbloco/Y no regime. -/
noncomputable def CB (α β A₀ L : ℝ) : ℝ :=
  Chat * ((7 * (6 * 2816 + 1) + 8 * 2816 * (2 + 2 * L ^ β)) * (2 * Real.exp (-(L ^ α / 5))) +
    2 * (72 * 2816 ^ 2 + 12 * 2816) * L ^ (-A₀) +
    2 * (L ^ (-A₀) + 4 * Real.exp (-(L ^ α))) * (2 + 2 * L ^ β)) +
  (48 * 2816 ^ 2 + 14 * 2816 + 1) * Cpsi * (2 / L ^ A₀)

/-- `E₁ = 2B/(nA+1)^k + (1+B)^k e^{−L^α/4}`, B = 2Rk. -/
noncomputable def E1 (α jj : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  2 * ((2 * R L * k : ℕ) : ℝ) / ((nA jj L : ℝ) + 1) ^ k +
    (1 + ((2 * R L * k : ℕ) : ℝ)) ^ k * Real.exp (-(L ^ α) / 4)

/-- `Fc` no regime (Y^{1/5} ≤ e^{2L^β/5}). -/
noncomputable def Fcb (β jj : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  ((nA jj L : ℝ) + 1) ^ k * Real.exp (2 * L ^ β / 5) + 2 ^ k * (Real.exp (2 * L ^ β) ^ k *
    (((nA jj L : ℝ) + 1) ^ (2 * k) * (Real.exp (2 * L ^ β) ^ k) ^ 2))

/-- `Q` no regime. -/
noncomputable def Qb (β jj : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  Real.exp (2 * L ^ β / 5) * Real.exp (2 * L ^ β) ^ (k * nA jj L) +
    2 * (Real.exp (2 * L ^ β) ^ (k * nA jj L) * Real.exp (2 * L ^ β) ^ k * Real.exp (2 * L ^ β) ^ k)

/-- `εb` no regime. -/
noncomputable def epsb (α jj : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  4 * ((nA jj L + 1 : ℕ) : ℝ) ^ k * (2 * Real.exp (-(L ^ α / 2))) +
    2 ^ k * (400 * ((nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) * Real.exp (-(5 / 28) * L ^ α))

/-- `Nb` no regime. -/
noncomputable def Nbb (β jj : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  ((nA jj L + 1 : ℕ) : ℝ) ^ k * (Real.exp (2 * L ^ β / 5) *
    (Real.exp (2 * L ^ β / 5) * Real.exp (2 * L ^ β) ^ (k * nA jj L) + 1)) +
  2 ^ k * (Real.exp (L ^ β / 4) * (((nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) * Real.exp (2 * L ^ β) ^ 2 *
    (2 * (Real.exp (2 * L ^ β) ^ (k * nA jj L) * Real.exp (2 * L ^ β)) * Real.exp (2 * L ^ β) + 1)))

/-- `Ω` no regime. -/
noncomputable def Omb (β L : ℝ) : ℝ := (4 * L ^ β + 2 * (L + 2)) / Real.log 2

end Rg

/-- **As desigualdades do regime** em L = ln x (todas valem para L grande: arquivo seguinte). -/
structure Regime (α β ζ δ' C A A₀ A₁ c₂ jj γ₀ C₁ : ℝ) (k : ℕ) (L : ℝ) : Prop where
  L13 : 13 ≤ L
  La : 100 ≤ L ^ α
  z : 9 * Real.exp (2 * L ^ β) ≤ Real.exp (L ^ ζ)
  N2 : Real.log 2 ≤ δ' * L
  R1 : 1 ≤ Rg.R L
  r2 : 2 * Rg.r0 α L ≤ Rg.R L
  cr : (c₂ + 2) * (Rg.r0 α L : ℝ) ≤ Rg.R L
  r0L : 2304 * (Rg.r0 α L : ℝ) ≤ L ^ (2 : ℝ)
  CB : 36 ^ k * (21 * Rg.CB α β A₀ L ^ 2) ≤ L ^ (-(4 * A₁ + 8)) / 9
  E1 : Rg.E1 α jj k L ≤ 1
  B1 : 1536 * 64 ^ k * Rg.E1 α jj k L ≤ L ^ (-(4 * A₁ + 8)) / 9
  M1 : 64 * 16 ^ k * (336 * L ^ (3 * A₀)) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ (2 * k) *
      (16 * L ^ (3 * A₀) * (k * (12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(L ^ α / 5))))))
      ≤ L ^ (-(4 * A₁ + 8)) / 9
  RC : 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k *
      (2 ^ k * (16 * (337 * L ^ (3 * A₀))) * ((1 + ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k * 4 ^ k)) ≤ L ^ c₂
  Rc : 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k ≤ L ^ c₂
  Z : (((2 * Rg.R L + 1) * (k * (Rg.nA jj L + 1)) : ℕ) : ℝ) ≤ L
  ZΔ : (((2 * Rg.R L + 1) * (k * (Rg.nA jj L + 1)) : ℕ) : ℝ) ^ 2 * (3 * k * Real.exp (-(L ^ α)))
      ≤ Real.exp (-(L ^ α / 2))
  big : (2 * Rg.R L * (c₂ + A₁) + 2) * Real.log L + Real.log 4608 ≤ Rg.r0 α L * (L ^ α / 2)
  tau : Rg.G γ₀ L * Rg.G γ₀ L * (24 * C₁ * Rg.G γ₀ L / Rg.κ δ' L +
      120 * (16384 * Rg.G γ₀ L / Rg.κ δ' L + 64 * (36864 * Rg.R L * Real.exp (-L))) +
      Rg.G γ₀ L * (30 / Rg.κ δ' L + 2 * C₁ * Rg.G γ₀ L / Rg.κ δ' L ^ 2)) ≤ L ^ (-(2 * Rg.R L * A₁)) / 3
  gPP : (Real.exp (2 * L ^ β) ^ (k * (Rg.nA jj L + 1) + 2 * Rg.R L * k)) ^ 5 *
      (Real.exp (2 * L ^ β) + 1) ^ (k * (Rg.nA jj L + 1) + 2 * Rg.R L * k) ≤ Rg.G γ₀ L
  gW0 : 4608 * ((2 * Rg.R L : ℕ) : ℝ) * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β) ≤ Rg.G γ₀ L
  gFQ : (((2 * Rg.R L : ℕ) : ℝ) + 1) * (2 + 2 * (Rg.Fcb β jj k L *
      (2 * (2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1)))) ≤ Rg.G γ₀ L
  gKp : 32 * (4608 * ((2 * Rg.R L : ℕ) : ℝ) * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) + 3 ≤ Rg.G γ₀ L
  gW : (513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * Rg.R L) * k : ℕ) : ℝ)) ^ k) ^ (2 * Rg.R L) ≤ Rg.G γ₀ L
  ce : 17 * (2 * (512 * (Rg.R L : ℝ) * (18 * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) + 1) + 1)
      ≤ 16 * Real.exp (2 * Rg.R L)
  T3 : (Rg.E β jj k L : ℝ) * (48 * (L ^ C) ^ 2 * 2 * L ^ (-A₁)) ≤ L ^ (-A) / 3
  T2 : (Rg.E β jj k L : ℝ) * (2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) *
      (495 * Rg.epsb α jj k L + C₁ * Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2)) ≤ L ^ (-A) / 3
  g18 : 36 * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β) + 19 ≤ Rg.G γ₀ L
  gSb : (Real.exp (2 * L ^ β) ^ (k * (Rg.nA jj L + 1)) * Real.exp (2 * L ^ β)) ^ 5 ≤ Rg.G γ₀ L
  gNb : Rg.Nbb β jj k L ≤ Rg.G γ₀ L
  gκV : (3 : ℝ) ^ (k * (Rg.nA jj L + 1)) ≤ Rg.G γ₀ L
  gTup : Real.exp (2 * L ^ β) ^ (k * (Rg.nA jj L + 1)) ≤ Rg.G γ₀ L
  gAf : Real.exp (2 * L ^ β) ^ k ≤ Rg.G γ₀ L
  gV : (3 : ℝ) ^ k ≤ Rg.G γ₀ L
  T1 : k * (Rg.nA jj L * Rg.Omb β L + (Rg.nA jj L : ℝ) ^ 2) * (3 * Real.exp (-(L ^ α))) * (L ^ C) ^ 2 *
      (3072 * L ^ 3 + 512 * (8 * Real.exp (2 * L ^ β - L / 4)) * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3))
      ≤ L ^ (-A) / 3

end H1Lichtman
