module

public import Brunnian.Germs.Rotation
public import Brunnian.Partner.Models

/-!
# A determinant test using product coordinates only

For a cutting chart, the comparison chart comes directly from the
given tube via two rotations of its sphere factor. Neither the choice
of center nor the permitted coordinate changes call for an ambient
motion. Such a motion is constructed below.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo
open scoped ContDiff

variable {X : Four} {K : Tubed X} {b : V → V} {s : ℝ}

/-- The rotations of the entire closed normal tube extend to a motion
of the ambient pair. -/
theorem turn_motion (e : SupportedIsotopyExtension) (c : X.Closed)
    (K : Tubed X) (a b : ℝ) :
    ∃ H : Motion true X.pts ∅, Preserves K H ∧
      EqOn (H.last ∘ K.tube) (K.tube ∘ turn a b) cap := by
  obtain ⟨A,hA⟩ := model_cap
  have ca : A.Compact := by rw [Body.Compact,hA]; exact standard_shapes.capCpt
  let v := fun z : ℝ × V => turn (z.1*a) (z.1*b) z.2
  let F := K.tube ∘ v
  have hs : SmoothOn F (TrackSpace cap) :=
    K.emb.smooth.comp (.of_contDiff (turn_smooth a b))
      (fun z hz => (turn_diff (z.1*a) (z.1*b)).maps hz.2)
  have em (t : ℝ) : IsEmb (fun y => F (t,y)) cap X.pts :=
    K.emb.comp (turn_diff (t*a) (t*b)).toIsEmb
  have q := e (X := X) ca isOpen_univ (F := fun _ : Unit => F)
  rw [hA] at q
  obtain ⟨_,_,_,H,u⟩ := q (fun _ => hs)
    (fun t _ => ⟨fun _ => em t,fun _ _ h => False.elim (h rfl)⟩)
    (fun _ _ hx => Or.inr ⟨fun _ _ => trivial,Or.inl
      (fun t _ => (Body.int_eq_of_closed c).ge ((em t).maps hx))⟩)
  have k (t) (ht : t ∈ Times) (x) (hx : x ∈ cap) :
      (H.F (t,K.tube x)).2 = K.tube (turn (t*a) (t*b) x) := by
    have eq : F (0,x) = K.tube x := by simp [F,v,turn_zero hx]
    have step : H.F (t,F (0,x)) = (t,F (t,x)) := u t ht () x hx
    rw [eq] at step
    exact congrArg Prod.snd step
  refine ⟨H.relax (empty_subset _),?_,?_⟩
  · intro t ht
    have same : EqOn ((fun y => (H.F (t,y)).2) ∘ K.tube) (K.tube ∘ turn (t*a) (t*b)) belt :=
      fun _ hx => k t ht _ hx.1
    change (fun y => (H.F (t,y)).2) '' (K.tube '' belt) = K.tube '' belt
    rw [← image_comp,image_congr same,image_comp,turn_belt]
  · intro x hx
    have h := k 1 (right_mem_Icc.mpr zero_le_one) x hx
    rw [one_mul,one_mul] at h
    exact h

/-- The tubular part of the reference chart, before applying the tube
embedding into the manifold. -/
def localPoint (s : ℝ) (x : Space) : V := Round.ki (ball s (write x))

theorem pole (hs : s^2 = 1) : localPoint s 0 = pt 0 0 s 0 0 := by
  have hz : ball s (write 0) = pt 0 0 s 0 0 := by
    simp [ball,r,sq4,write,ht]
  rw [localPoint,hz,Round.ki,Round.v,squareSum25]
  change Round.scale (5/4) (√(s^2 + 0^2 + 0^2))⁻¹ (pt 0 0 s 0 0) = _
  rw [hs]
  funext j
  unfold Round.scale pt
  split_ifs <;> norm_num
  omega

theorem local_inside (hs : s^2 = 1) : ∀ᶠ x in 𝓝 (0 : Space), localPoint s x ∈ cap := by
  obtain ⟨T,o,z,m⟩ := small_disk
  have cont : ContinuousAt (ball s ∘ write) 0 := by
    have h : ContDiffOn ℝ ∞ (ball s ∘ write) T := by
      have sm : SmoothOn (ball s ∘ write) T :=
        (smooth_ball s).comp (.of_contDiff write_smooth) m
      intro x hx
      obtain ⟨U,op,mem,f,hf,d⟩ := sm x hx
      apply ContDiffAt.contDiffWithinAt
      exact (hf.contDiffAt (op.mem_nhds mem)).congr_of_eventuallyEq
        (show (ball s ∘ write) =ᶠ[𝓝 x] f from
          ((o.inter op).eventually_mem ⟨hx,mem⟩).mono fun _ h => d h)
    exact (h.contDiffAt (o.mem_nhds z)).continuousAt
  have u : Continuous Round.u := by unfold Round.u; simp only [squareSum02]; fun_prop
  have h : Round.u ((ball s ∘ write) 0) < 16/25 := by
    norm_num [Round.u,squareSum02,ball,pt,write]
  filter_upwards [o.eventually_mem z,(u.continuousAt.comp cont).eventually
    (gt_mem_nhds h)] with x hx h'
  exact Round.ki_maps ⟨(ball_emb hs).maps (m hx),le_of_lt h'⟩

def reference (s : ℝ) (K : Tubed X) (a b : ℝ) := K.tube ∘ turn a b ∘ localPoint s

theorem all_centers (hs : s^2 = 1) {y : V} (hy : y ∈ K.knot) :
    ∃ a b : ℝ, reference s K a b 0 = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨a,b,e⟩ := turn_transitive hs hx
  exact ⟨a,b,by rw [reference,comp_apply,comp_apply,pole hs,e]⟩

/-- Opposite hemisphere signs give the opposite surface conventions,
with a common normal convention. The test involves only tube and ball
coordinates, and derivatives of a change of coordinates at zero. -/
def ProductBall (s : ℝ) (K : Tubed X) (b : V → V) : Prop :=
  CutsDisk K b ∧ ∃ (α β : ℝ) (f : Space → Space), Adapted f ∧
    ∀ᶠ x in 𝓝 (0 : Space), reference s K α β x = b (write (f x))

theorem ProductBall.oriented (h : ProductBall s K b) (e : SupportedMarkedIsotopyExtension)
    (cx : X.Closed) (hs : s^2 = 1) (hb : IsEmb b (disk 4) X.pts) :
    OrientedBall s K b := by
  obtain ⟨cut,a,c,f,p,q⟩ := h
  obtain ⟨H,g,w⟩ := turn_motion e.plain cx K a c
  refine SignedBall.oriented ⟨cut,H,f,g,p,?_⟩ e cx hs hb
  filter_upwards [q,local_inside hs] with x hq hx
  exact (w hx).trans hq

theorem product_of_fixed (hs : s^2 = 1) (h : FixedBall s K b) : ProductBall s K b := by
  obtain ⟨U,op,z,r⟩ := h.germ
  refine ⟨h.cut,0,0,id,adapted_id,?_⟩
  obtain ⟨T,o,m,j⟩ := small_disk
  have z' : write 0 ∈ U := by rwa [show write 0 = 0 from by funext i; fin_cases i <;> rfl]
  filter_upwards [write_smooth.continuous.continuousAt.eventually (op.eventually_mem z'),
    o.eventually_mem m,local_inside hs] with x hx xt ht
  rw [reference,comp_apply,comp_apply,turn_zero ht]
  exact (r ⟨hx,j xt⟩).symm

end Brunnian.Germs
