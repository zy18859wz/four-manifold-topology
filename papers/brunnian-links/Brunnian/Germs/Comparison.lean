module

public import Brunnian.Germs.Motion

/-!
# Testing an adapted germ by two determinants

The signs are computed on the normal quotient and tangent plane,
in that order. There is no orthogonality or block diagonal condition
on the differential. Every adapted germ with those two positive signs
is realized near the center by a smooth motion of the whole pair.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits
open scoped ContDiff

structure Adapted (f : Space → Space) : Prop where
  zero : f 0 = 0
  germ : ∃ U : Set Space, IsOpen U ∧ (0 : Space) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    ∀ x ∈ U, x.1 = 0 → (f x).1 = 0
  normal_pos : 0 < determinant (normal (fderiv ℝ f 0))
  tangent_pos : 0 < determinant (tangent (fderiv ℝ f 0))

theorem adapted_id : Adapted id := by
  refine ⟨rfl,⟨univ,isOpen_univ,trivial,contDiffOn_id,fun _ _ h => h⟩,?_,?_⟩
  · rw [fderiv_id]
    exact id_positive.normal_pos
  · rw [fderiv_id]
    exact id_positive.tangent_pos

variable {X : Four} {K : Tubed X} {b : V → V} {f : Space → Space} {a : ℝ}

theorem Adapted.positive (h : Adapted f) : Positive (fderiv ℝ f 0) := by
  refine ⟨?_,h.normal_pos,h.tangent_pos⟩
  obtain ⟨U,op,z,sm,p⟩ := h.germ
  let i := ContinuousLinearMap.inr ℝ Axis Axis
  have near : ∀ᶠ x in 𝓝 (0 : Axis), (f (i x)).1 = 0 :=
    (i.continuous.continuousAt.eventually (op.eventually_mem (show i 0 ∈ U by
      rw [map_zero]; exact z))).mono (fun _ hx => p _ hx rfl)
  have d := ((sm.contDiffAt (op.mem_nhds z)).differentiableAt (by simp)).hasFDerivAt
  have zero : HasFDerivAt (fun x => (f (i x)).1) (0 : Axis →L[ℝ] Axis) 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Axis) (0 : Axis)).congr_of_eventuallyEq near
  have dd := d.fst.comp (0 : Axis) i.hasFDerivAt
  have eq := dd.unique zero
  intro v
  exact DFunLike.congr_fun eq v

theorem Adapted.related (h : Adapted f) (s : SupportedMarkedIsotopyExtension) (cx : X.Closed)
    (e : IsEmb b (disk 4) X.pts) (k : CutsDisk K b) :
    Related K (b ∘ write) (chart b f) := by
  obtain ⟨U,op,z,sm,p⟩ := h.germ
  obtain ⟨R,q,i,j⟩ := h.positive.segments
  have a := (family_segment op z contDiffOn_id rfl (fun _ _ t => t) q
    (by rw [fderiv_id]; exact i)).ambient s cx e k
  have d := (family_segment op z sm h.zero p q j).ambient s cx e k
  have h₁ : (fun x => segment R id (0,x)) = R := by ext <;> simp [segment]
  have h₂ : (fun x => segment R f (0,x)) = R := by ext <;> simp [segment]
  have h₃ : (fun x => segment R id (1,x)) = id := by ext <;> simp [segment]
  have h₄ : (fun x => segment R f (1,x)) = f := by ext <;> simp [segment]
  rw [h₁,h₃] at a
  rw [h₂,h₄] at d
  exact a.symm.trans d

/-- At the two centers compare the derivatives in adapted coordinates.
The motion transports the centers in the oriented pair. Only the two
determinants are prescribed for the coordinate change at that point. -/
def SignedBall (a : ℝ) (K : Tubed X) (b : V → V) : Prop :=
  CutsDisk K b ∧ ∃ (H : Motion true X.pts ∅) (f : Space → Space),
    Preserves K H ∧ Adapted f ∧
    ∀ᶠ x in 𝓝 (0 : Space), H.last (centerChart a K (write x)) = b (write (f x))

theorem signed_of_oriented (h : OrientedBall a K b) : SignedBall a K b := by
  obtain ⟨H,U,op,z,p,w⟩ := h.sense
  refine ⟨h.cut,H,id,p,adapted_id,?_⟩
  obtain ⟨T,o,m,r⟩ := small_disk
  have z' : write 0 ∈ U := by rwa [show write 0 = 0 from by funext j; fin_cases j <;> rfl]
  filter_upwards [write_smooth.continuous.continuousAt.eventually (op.eventually_mem z'),
    o.eventually_mem m] with x hx xt
  exact (w ⟨hx,r xt⟩).symm

theorem SignedBall.oriented (h : SignedBall a K b) (s : SupportedMarkedIsotopyExtension)
    (cx : X.Closed) (ha : a^2 = 1) (e : IsEmb b (disk 4) X.pts) :
    OrientedBall a K b := by
  obtain ⟨k,H,f,p,hf,w⟩ := h
  have m : Related K (centerChart a K ∘ write) (chart b f) := by
    obtain ⟨U,op,z,r⟩ := PairMotion.chart_near K ha
    obtain ⟨T,o,t,q⟩ := small_disk
    have z' : write 0 ∈ U := by rwa [show write 0 = 0 from by funext j; fin_cases j <;> rfl]
    refine ⟨H,p,?_⟩
    filter_upwards [w,write_smooth.continuous.continuousAt.eventually (op.eventually_mem z'),
      o.eventually_mem t] with x hx hu ht
    exact ⟨r ⟨hu,q ht⟩,hx⟩
  obtain ⟨G,g,eq⟩ := m.trans (hf.related s cx e k).symm
  have near := (read_smooth.continuous.continuousAt (x := (0 : V))).eventually
    (show ∀ᶠ x in 𝓝 (read 0), _ from eq)
  obtain ⟨W,sub,op,z⟩ := mem_nhds_iff.mp near
  refine ⟨k,G,W,op,z,g,?_⟩
  intro x hx
  have i : G.last (centerChart a K (write (read x))) = b (write (read x)) := (sub hx.1).2
  rw [write_read hx.2.1] at i
  exact i.symm

end Brunnian.Germs
