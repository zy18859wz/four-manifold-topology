module

public import Formal.Infinity
public import Formal.Tube

@[expose] public section
noncomputable section
namespace Niu
open Topology

variable {X Z : Type} [MetricSpace X] [MetricSpace Z]

/-- The radial coordinates used in descent. The omitted axis endpoints can
be specified independently. Only these coordinate properties enter here. -/
structure Radial (v : Visual X Z) (g : X ≃ₜ X) where
  r : W → Z
  emb : IsEmbedding r
  inside : ∀ w : W, r w ∈ Set.range v.ι ↔ ‖w.2.val‖ < 1
  onto : ∀ x : X, ∃ w : W, r w = v.ι x
  translate : ∀ w : W, ∀ x : X, r w = v.ι x → ∀ n : ℤ, r (w.1+n,w.2) = v.ι ((g ^ n) x)

namespace Radial
variable {v : Visual X Z} {g : X ≃ₜ X} (R : Radial v g)

theorem in_image (F : X ≃ₜ X) (w : W) :
    ∃ u : W, R.r u = v.fill F (R.r w) := by
  by_cases h : R.r w ∈ Set.range v.ι
  · obtain ⟨x,hx⟩ := h
    rw [← hx, v.fill_in]
    exact R.onto _
  · rw [v.fill_out _ h]
    exact ⟨w, rfl⟩

/-- Restrict the filled map to the partial visual space and pull back to the strip. -/
def transport (F : X ≃ₜ X) (w : W) : W := (R.in_image F w).choose

theorem image_transport (F : X ≃ₜ X) (w : W) :
    R.r (R.transport F w) = v.fill F (R.r w) := (R.in_image F w).choose_spec

theorem transport_in (F : X ≃ₜ X) {w : W} {x : X} (e : R.r w = v.ι x) :
    R.r (R.transport F w) = v.ι (F x) := by rw [R.image_transport, e, v.fill_in]

theorem transport_out (F : X ≃ₜ X) {w : W} (h : ‖w.2.val‖ = 1) :
    R.transport F w = w := by
  apply R.emb.injective
  rw [R.image_transport, v.fill_out]
  rw [R.inside, h]
  exact lt_irrefl _

theorem transport_left (F : X ≃ₜ X) : Function.LeftInverse (R.transport F.symm) (R.transport F) := by
  intro w
  apply R.emb.injective
  rw [R.image_transport, R.image_transport]
  exact v.fill_left F.left_inv (R.r w)

theorem transport_shift (F : X ≃ₜ X) (h : Commute F g) (w : W) (n : ℤ) :
    R.transport F (w.1 + n,w.2) = ((R.transport F w).1 + n,(R.transport F w).2) := by
  rcases (disk_le w.2).eq_or_lt with hb | hi
  · rw [R.transport_out F (w := (w.1+n,w.2)) hb, R.transport_out F (w := w) hb]
  obtain ⟨x,hx⟩ := (R.inside w).mpr hi
  apply R.emb.injective
  rw [R.transport_in F (R.translate w x hx.symm n),
    R.translate _ _ (R.transport_in F hx.symm) n]
  exact congrArg v.ι (congrArg (fun k : X ≃ₜ X => k x) (h.zpow_right n).eq)

theorem transport_joint {P : Type} [MetricSpace P] (F : P → X ≃ₜ X)
    (D : ℝ) (b : ∀ t x, dist x (F t x) ≤ D)
    (hc : Continuous (fun p : P × X => F p.1 p.2)) :
    Continuous (fun p : P × W => R.transport (F p.1) p.2) := by
  apply R.emb.continuous_iff.mpr
  simp only [Function.comp_def, R.image_transport]
  exact (v.joint (fun t => F t) D b hc).comp
    (continuous_fst.prodMk (R.emb.continuous.comp continuous_snd))

/-- A chosen representative of each orbit. Invariance is needed to evaluate
this formula using a different representative. -/
def down (F : X ≃ₜ X) (u : V) : V :=
  proj (R.transport F (proj_surjective u).choose)

theorem down_proj (F : X ≃ₜ X) (h : Commute F g) (w : W) :
    R.down F (proj w) = proj (R.transport F w) := by
  let a := (proj_surjective (proj w)).choose
  have e : proj a = proj w := (proj_surjective (proj w)).choose_spec
  obtain ⟨n,hn⟩ := (proj_eq_iff a w).mp e
  change proj (R.transport F a) = proj (R.transport F w)
  rw [hn]
  exact (proj_eq_iff _ _).mpr ⟨n, R.transport_shift F h w n⟩

theorem down_left (F : X ≃ₜ X) (h : Commute F g) :
    Function.LeftInverse (R.down F.symm) (R.down F) := by
  intro u
  obtain ⟨w,rfl⟩ := proj_surjective u
  rw [R.down_proj F h, R.down_proj F.symm h.inv_left, R.transport_left]

theorem down_joint {P : Type} [MetricSpace P] (F : P → X ≃ₜ X)
    (h : ∀ t, Commute (F t) g) (D : ℝ) (b : ∀ t x, dist x (F t x) ≤ D)
    (hc : Continuous (fun p : P × X => F p.1 p.2)) :
    Continuous (fun p : P × V => R.down (F p.1) p.2) := by
  have hi : IsOpenMap (id : P → P) := fun s hs => by simpa using hs
  have hq : IsQuotientMap (Prod.map (id : P → P) proj) := by
    apply (hi.prodMap isOpenMap_proj).isQuotientMap (continuous_id.prodMap continuous_proj)
    rintro ⟨t,u⟩
    obtain ⟨w,rfl⟩ := proj_surjective u
    exact ⟨(t,w),rfl⟩
  apply hq.continuous_iff.mpr
  change Continuous (fun p : P × W => R.down (F p.1) (proj p.2))
  simp_rw [R.down_proj _ (h _)]
  exact continuous_proj.comp (R.transport_joint F D b hc)

theorem continuous_down (F : X ≃ₜ X) (h : Commute F g)
    (b : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) : Continuous (R.down F) := by
  obtain ⟨D,hb⟩ := b
  exact (R.down_joint (fun _ : ℝ => F) (fun _ => h) D (fun _ => hb)
    (F.continuous.comp continuous_snd)).comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

/-- The induced homeomorphism of the compact tube, fixing the radial boundary. -/
def descend (F : X ≃ₜ X) (h : Commute F g) (b : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) :
    ↥Rel := by
  let H : V ≃ₜ V :=
    { toFun := R.down F
      invFun := R.down F.symm
      left_inv := R.down_left F h
      right_inv := R.down_left F.symm h.inv_left
      continuous_toFun := R.continuous_down F h b
      continuous_invFun := R.continuous_down F.symm h.inv_left
        (b.imp fun _ hb => Visual.inverse_bound hb) }
  refine ⟨H, ?_⟩
  intro u hu
  obtain ⟨w,rfl⟩ := proj_surjective u
  change R.down F (proj w) = proj w
  change ‖w.2.val‖ = 1 at hu
  rw [R.down_proj F h, R.transport_out F hu]

theorem descend_apply (F : X ≃ₜ X) (h : Commute F g) (b : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D)
    {w w' : W} {x : X} (e : R.r w = v.ι x) (e' : R.r w' = v.ι (F x)) :
    (R.descend F h b).val (proj w) = proj w' := by
  change R.down F (proj w) = proj w'
  rw [R.down_proj F h]
  exact congrArg proj (R.emb.injective ((R.transport_in F e).trans e'.symm))

theorem descend_joint (F : unitInterval → X ≃ₜ X) (h : ∀ t, Commute (F t) g)
    (D : ℝ) (b : ∀ t x, dist x (F t x) ≤ D)
    (hc : Continuous (fun p : unitInterval × X => F p.1 p.2))
    (hi : Continuous (fun p : unitInterval × X => (F p.1).symm p.2)) :
    RelJoint (fun t => R.descend (F t) (h t) ⟨D,b t⟩) :=
  ⟨R.down_joint F h D b hc,
    R.down_joint (fun t => (F t).symm) (fun t => (h t).inv_left) D
      (fun t => Visual.inverse_bound (b t)) hi⟩

theorem transport_mul (F K : X ≃ₜ X) (w : W) :
    R.transport (F * K) w = R.transport F (R.transport K w) := by
  apply R.emb.injective
  rw [R.image_transport, R.image_transport, R.image_transport]
  by_cases hw : R.r w ∈ Set.range v.ι
  · obtain ⟨x,hx⟩ := hw
    simp only [← hx, v.fill_in, Homeomorph.mul_apply]
  · rw [v.fill_out _ hw, v.fill_out _ hw, v.fill_out _ hw]

theorem descend_mul (F K : X ≃ₜ X) (hF : Commute F g) (hK : Commute K g)
    (bF : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) (bK : ∃ D : ℝ, ∀ x, dist x (K x) ≤ D)
    (bFK : ∃ D : ℝ, ∀ x, dist x ((F * K) x) ≤ D) :
    R.descend (F * K) (hF.mul_left hK) bFK = R.descend F hF bF * R.descend K hK bK := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro u
  obtain ⟨w,rfl⟩ := proj_surjective u
  change R.down (F * K) (proj w) = R.down F (R.down K (proj w))
  rw [R.down_proj _ (hF.mul_left hK), R.down_proj K hK, R.down_proj F hF, R.transport_mul]

end Radial

end Niu
