/-
# O traço T_R como soma de passeios   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Item (c) da etapa 1.3: ligar o traço T_R da Prop. 9.6
  (hipótese h96) ao momento com memória; primeiro passo: T_R como soma sobre passeios.

DEFINIÇÕES
  Kw Dd s l s' = (nA+1)^{−k}·[bom s]·termoT(l; s, s')·[bom s'] (o núcleo de A = GTG com a posição l).

O QUE ESTÁ PROVADO
  * `soma_Kw` : Σ_l Kw s l s' = A(s, s').
  * `pow_mulVec_cauda` : A^N u = cauda N Kw u.
  * `TR_hist` : T_R = Σ_v Re Σ_{f, g} [π f₀ = v]·∏_e Kw(f_e, g_e, f_{e+1})·[π f_{2R} = v]
    (passeios de comprimento 2R com as posições de cada aresta).

HIPÓTESES (não provadas aqui)
  * nenhuma além das definições.

DE ONDE VÊM AS HIPÓTESES
  * —
-/
import H13NormaAssinada
import Mathlib.Tactic

open Finset CircleMethod Matrix

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defs
variable (O : DadosOp)

open Classical in
/-- O núcleo dos passeios com a posição explícita: `A(s, s') = Σ_l Kw s l s'`. -/
noncomputable def Kw (Dd : ℝ) (s : O.estados Dd) (l : O.J → Fin (O.nA + 1))
    (s' : O.estados Dd) : ℂ :=
  ((1 / ((O.nA + 1 : ℝ) ^ O.J.card) : ℝ) : ℂ) * (if O.bomL s.1 then 1 else 0) *
    O.termoT Dd l s.1 s'.1 * (if O.bomL s'.1 then 1 else 0)

end defs

theorem soma_Kw (Dd : ℝ) (s s' : O.estados Dd) :
    ∑ l, O.Kw Dd s l s' = O.Amat O.bomL Dd s s' := by
  classical
  unfold Kw Amat nucleo
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem pow_mulVec_cauda (Dd : ℝ) (N : ℕ) (u : O.estados Dd → ℂ) :
    (O.Amat O.bomL Dd ^ N) *ᵥ u = cauda N (fun _ => O.Kw Dd) u := by
  induction N with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ N ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, cauda_succ_op]
    funext s
    unfold opK mulVec dotProduct
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    simp only [← soma_Kw, Finset.sum_mul]

/-- **O traço `T_R` como soma de passeios** (cada passeio com as posições `l` de cada aresta). -/
theorem TR_hist (Dd : ℝ) (R : ℕ) :
    TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R =
      ∑ v ∈ Finset.univ.image (O.piV Dd), (∑ f : Fin (2 * R + 1) → O.estados Dd,
        ∑ g : Fin (2 * R) → (O.J → Fin (O.nA + 1)),
          (if O.piV Dd (f 0) = v then (1 : ℂ) else 0) *
          (∏ e : Fin (2 * R), O.Kw Dd (f e.castSucc) (g e) (f e.succ)) *
          (if O.piV Dd (f (Fin.last (2 * R))) = v then (1 : ℂ) else 0)).re := by
  unfold TRsoma
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have hT := adj_T (O.Amat O.bomL Dd) (Amat_herm O.bomL Dd)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_pot_auto _ hT R, ← map_pow]
  unfold uV
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, pow_mulVec_cauda]
  have hexp := expande (σ := O.estados Dd) (Ch := O.J → Fin (O.nA + 1)) (2 * R) (fun _ => O.Kw Dd)
    (fun s => if O.piV Dd s = v then (1 : ℂ) else 0) (fun s => if O.piV Dd s = v then (1 : ℂ) else 0)
  rw [hexp, RCLike.re_to_complex]
  unfold dotProduct
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hs : O.piV Dd s = v
  · simp [hs]
  · simp [hs]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.TR_hist
