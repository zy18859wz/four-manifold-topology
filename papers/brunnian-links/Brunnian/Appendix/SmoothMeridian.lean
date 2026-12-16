module

public import Brunnian.Appendix.NormalMeridian
public import Brunnian.Appendix.SmoothChart

/-!
# Smooth and topological meridians agree

We may prescribe an arbitrarily small smooth normal coordinate disk at
any point of a connected component. A homeomorphism of the ambient pairs
may move that disk to a merely topological disk. The resulting class is
still a smooth meridian, including its basing up to the choice of path.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.Link
open Set Function Topology CategoryTheory

variable {n m : ℕ} {L U : Link n m} {i : Fin m}
    {b : L.Complement} {μ ν : FundamentalGroup L.Complement b}

/-- The very same based class is represented in any specified chart. -/
theorem meridian_iff_turns (hn : 1 ≤ n) (A : PairChart L) (hc : A.a 0 ∈ L.component i) :
    L.IsMeridian b i μ ↔ A.Turns b μ :=
  meridian_iff_turns_of_charts hn (fun _ hp => by
    obtain ⟨C,hC,_⟩ := smooth_chart_at hp
    exact ⟨C,hC⟩) A hc

theorem IsMeridian.smooth_within (h : L.IsMeridian b i μ) (hn : 1 ≤ n)
    {p} (hp : p ∈ L.component i) {V} (hv : V ∈ 𝓝 p) :
    ∃ A : PairChart L, A.a 0 = p ∧ A.Smooth ∧ range A.a ⊆ V ∧ A.Turns b μ := by
  obtain ⟨A,q,s,r,_⟩ := smooth_chart_within hp hv
  exact ⟨A,q,s,r,(meridian_iff_turns hn A (q.symm ▸ hp)).mp h⟩

theorem IsMeridian.conjugate (h : L.IsMeridian b i μ) (k : L.IsMeridian b i ν) (hn : 1 ≤ n) :
    ∃ u : FundamentalGroup L.Complement b, Signed ν (u * μ * u⁻¹) := by
  obtain ⟨A,hA,β,v⟩ := h.chart
  obtain ⟨γ,w⟩ := (meridian_iff_turns hn A hA).mp k
  rw [← based] at v w
  let e := (basing β).symm ≪≫ basing γ
  refine ⟨End.of e.hom,?_⟩
  have z := v.map e.conj
  dsimp only [e] at z
  rw [Iso.trans_conj (basing β).symm (basing γ) ((basing β).conj (loopClass A.circle)),
    Iso.symm_self_conj] at z
  have a : e.conj μ = (End.of e.hom : FundamentalGroup L.Complement b) * μ *
      (End.of e.hom)⁻¹ := by
    have q : (End.of e.hom : FundamentalGroup L.Complement b)⁻¹ = End.of e.inv := by
      apply inv_eq_of_mul_eq_one_left
      exact congrArg End.of e.hom_inv_id
    rw [q]
    apply End.ext
    simp only [Iso.conj_apply_asHom,End.mul_asHom]
  rw [← a]
  exact w.trans z.symm

def SmoothMeridian (L : Link n m) (b : L.Complement) (i : Fin m)
    (μ : FundamentalGroup L.Complement b) : Prop :=
  ∃ A : PairChart L, A.Smooth ∧ A.a 0 ∈ L.component i ∧ A.Turns b μ

theorem smoothMeridian_iff (hn : 1 ≤ n) : L.SmoothMeridian b i μ ↔ L.IsMeridian b i μ := by
  constructor
  · rintro ⟨_,_,c,h⟩
    exact h.meridian c
  · intro h
    obtain ⟨p,hp⟩ := (L.component_connected hn i).nonempty
    obtain ⟨A,q,s,_,r⟩ := h.smooth_within hn hp (Filter.univ_mem)
    exact ⟨A,s,q.symm ▸ hp,r⟩

theorem SmoothMeridian.transport (h : S (n + 2) ≃ₜ S (n + 2)) (hh : h '' L.support = U.support)
    (hn : 1 ≤ n) {j : Fin m} (hij : h '' L.component i = U.component j)
    (hμ : L.SmoothMeridian b i μ) :
    U.SmoothMeridian (complementHomeomorph h hh b) j (induced (complementHomeomorph h hh) b μ) :=
  (smoothMeridian_iff hn).mpr
    (IsMeridian.transport h hh hij ((smoothMeridian_iff hn).mp hμ))

end Brunnian.Appendix.Link
