module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {q : M}
  {d : Deck (FundamentalGroup M q) M X}

namespace Marked
open FundamentalGroup

/-- The path-level formula for Mathlib's basepoint-change map.
The return path r is traversed in reverse before traversing the mapped loop. -/
theorem conjugated (f : M ≃ₜ M) (r : Path (f q) q) (l : Path q q) :
    fundamentalGroupMulEquivOfPath r (map (asMap f) q (fromPath ⟦l⟧)) =
      fromPath ⟦r.symm.trans ((l.map f.continuous).trans r)⟧ := rfl

theorem representative (a : FundamentalGroup M q) : ∃ l : Path q q, a = fromPath ⟦l⟧ := by
  obtain ⟨l, h⟩ := Quotient.exists_rep (toPath a)
  exact ⟨l, congrArg fromPath h.symm⟩

/-- Concatenation commutes with projection without transporting endpoint types. -/
theorem project_trans (p : X → M) {x y z : X} {a b c : M}
    {s : Path x y} {t : Path y z} {u : Path a b} {v : Path b c}
    (hs : ∀ i, p (s i) = u i) (ht : ∀ i, p (t i) = v i) :
    ∀ i, p ((s.trans t) i) = (u.trans v) i := by
  intro i
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hs _
  · exact ht _

/-- Choose a lift of the map whose value at x is prescribed by the return path. -/
theorem lift_along (d : Deck (FundamentalGroup M q) M X) (x : X) (hx : d.p x = q)
    (f : M ≃ₜ M) (r : Path (f q) q) :
    ∃ (F : X ≃ₜ X), d.Over f F ∧ ∃ R : Path x (F x), ∀ t, d.p (R t) = r.symm t := by
  obtain ⟨k,hk,h₀⟩ := d.cov.exists_path_lifts r.symm x (r.symm.source.trans hx.symm)
  obtain ⟨F,hF⟩ := d.lift_exists f
  have he : d.p (F x) = d.p (k 1) := by
    rw [hF, hx]
    exact ((congrFun hk 1).trans r.symm.target).symm
  obtain ⟨a,ha⟩ := (d.fiber _ _).mp he
  refine ⟨d.ρ a * F, ?_, ⟨k,h₀,ha.symm⟩, fun t => congrFun hk t⟩
  simpa only [one_mul] using (d.deck_over a).mul hF

/-- Basepoint change is derived from the marking via an actual lift of the conjugated loop. -/
theorem compare (h : Marked q d) : BaseChange q d.act := by
  obtain ⟨x,hx,mark⟩ := h
  intro f r
  obtain ⟨F,hF,R,hR⟩ := lift_along d x hx f r
  refine ⟨d.twist hF, d.outer_eq hF, ?_⟩
  intro a
  obtain ⟨l,rfl⟩ := representative a
  obtain ⟨k,hk,h₀⟩ := d.cov.exists_path_lifts l x (l.source.trans hx.symm)
  let a : FundamentalGroup M q := fromPath ⟦l⟧
  let s := (d.twist hF a)⁻¹
  have hk₁ : k 1 = d.ρ a⁻¹ x := mark l k h₀ (fun t => congrFun hk t)
  have e : F (k 1) = d.ρ s (F x) := by
    rw [hk₁, show s = d.twist hF a⁻¹ from (map_inv _ _).symm,
      d.twist_eq hF, Homeomorph.mul_apply, Homeomorph.inv_apply,
      F.symm_apply_apply, Homeomorph.mul_apply]
  let K : Path (F x) (d.ρ s (F x)) :=
    ⟨(asMap F).comp k, congrArg F h₀, e⟩
  have hK : ∀ t, d.p (K t) = (l.map f.continuous) t := by
    intro t
    exact (hF (k t)).trans (congrArg f (congrFun hk t))
  let T := R.symm.map (d.ρ s).continuous
  have hT : ∀ t, d.p (T t) = r t := by
    intro t
    have p : d.p (R.symm t) = r.symm.symm t := hR _
    rw [Path.symm_symm] at p
    exact (d.project s (R.symm t)).trans p
  let P := R.trans (K.trans T)
  have hP : ∀ t, d.p (P t) = (r.symm.trans ((l.map f.continuous).trans r)) t :=
    project_trans d.p hR (project_trans d.p hK hT)
  rw [conjugated]
  apply inv_injective
  apply d.orbit_inj x
  exact P.target.symm.trans (mark _ P P.source hP)

end Marked
end Niu
