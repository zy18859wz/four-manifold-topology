module

public import Brunnian.Units.Oriented

/-!
# Matching parametrized cutting balls in a sphere pair

Shrink both balls into their prescribed germs. At the common scale the
motions in the germ definition identify every parameter. Extend the
radial shrinkings in the ambient pair and undo the second shrinking.
The extension input concerns a single smooth path of disk embeddings.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Stereo
open scoped ContDiff

/-- Isotopy extension for a compact coordinate ball meeting a smooth
submanifold in its coordinate plane. Only the last diffeomorphism is
needed. The velocity of the given track along the plane is tangent to
the submanifold. The ordinary vector field proof of isotopy extension
therefore works with vector fields tangent to that submanifold. -/
def PairMotion : Prop :=
  ∀ {X : Four}, X.Closed → ∀ {J : Region}, SmoothCore J X.pts →
    ∀ (F : ℝ × V → V), SmoothOn F (TrackSpace (disk 4)) →
      (∀ t ∈ Times, IsEmb (fun x => F (t,x)) (disk 4) X.pts) →
      (∀ t ∈ Times, ∀ x ∈ disk 4, F (t,x) ∈ J ↔ x 0 = 0 ∧ x 1 = 0) →
      ∃ f, IsDiff f X.pts X.pts ∧ f '' J = J ∧ ∀ x ∈ disk 4, f (F (0,x)) = F (1,x)

namespace PairMotion

variable {c s : ℝ} {X : Four} {K : Tubed X} {b d f g : V → V}

theorem scale (hc : 0 < c) (hl : c ≤ 1) :
    IsEmb (fun x : V => c • x) (disk 4) (disk 4) := by
  refine ⟨?_,.of_contDiff (by fun_prop),fun x => c⁻¹ • x,?_,.of_contDiff (by fun_prop)⟩
  · intro x hx
    refine ⟨fun j hj => by simp [hx.1 j hj], ?_⟩
    have eq : squareSum 0 4 (c • x) = c^2 * squareSum 0 4 x := by
      simp only [sq4, Pi.smul_apply, smul_eq_mul]
      ring
    change squareSum 0 4 (c • x) ≤ 1
    rw [eq]
    exact (mul_le_of_le_one_right (sq_nonneg _) hx.2).trans (by nlinarith)
  · intro x _
    exact inv_smul_smul₀ hc.ne' x

theorem shrink (p : PairMotion) (hx : X.Closed) (hb : IsEmb b (disk 4) X.pts)
    (cut : CutsDisk K b) (hc : 0 < c) (hl : c ≤ 1) :
    ∃ f, IsDiff f X.pts X.pts ∧ f '' K.knot = K.knot ∧
      ∀ x ∈ disk 4, f (b x) = b (c • x) := by
  let a := fun t : ℝ => 1 - t + t * c
  let e := fun z : ℝ × V => a z.1 • z.2
  have pos (t : ℝ) (ht : t ∈ Times) : 0 < a t := by
    dsimp [a]
    nlinarith [ht.1,ht.2]
  have emb (t : ℝ) (ht : t ∈ Times) : IsEmb (fun x => e (t,x)) (disk 4) (disk 4) :=
    scale (pos t ht) (by dsimp [a]; nlinarith [ht.1])
  have sm : SmoothOn e (TrackSpace (disk 4)) := .of_contDiff (by dsimp [e,a]; fun_prop)
  have hs := hb.smooth.comp sm (fun z hz => (emb _ hz.1).maps hz.2)
  have meets (t : ℝ) (ht : t ∈ Times) (x) (hx' : x ∈ disk 4) :
      (b ∘ e) (t,x) ∈ K.knot ↔ x 0 = 0 ∧ x 1 = 0 := by
    rw [comp_apply,cut _ ((emb t ht).maps hx')]
    simp [e,(pos t ht).ne']
  obtain ⟨f,hf,fk,h⟩ := p hx K.smooth_core (b ∘ e) hs
    (fun t ht => hb.comp (emb t ht)) meets
  exact ⟨f,hf,fk,fun x hx' => by simpa [e,a] using h x hx'⟩

theorem radius (compact : IsCompact (disk 4)) {U : Region} (op : IsOpen U)
    (zero : (0 : V) ∈ U) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ disk 4, c • x ∈ U ∩ disk 4 := by
  let e := fun z : ℝ × V => z.1 • z.2
  have he : Continuous e := by dsimp [e]; fun_prop
  have z : {(0:ℝ)} ×ˢ disk 4 ⊆ e ⁻¹' U := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    simpa [e,ht] using zero
  obtain ⟨I,W,hI,_,hi,hw,hn⟩ := generalized_tube_lemma isCompact_singleton compact
    (op.preimage he) z
  obtain ⟨ε,hε,heps⟩ := Metric.isOpen_iff.mp hI 0 (hi (mem_singleton _))
  let c := min (ε / 2) 1
  have hp : 0 < c := lt_min (by positivity) zero_lt_one
  have hl : c ≤ 1 := min_le_right _ _
  have hi' : c ∈ I := by
    apply heps
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨c,hp,hl,fun x hx => ⟨hn (show (c,x) ∈ I ×ˢ W from ⟨hi',hw hx⟩),
    (scale hp hl).maps hx⟩⟩

theorem chart_near (K : Tubed X) (hs : s^2 = 1) :
    ∃ U : Region, IsOpen U ∧ (0 : V) ∈ U ∧ MapsTo (centerChart s K) (U ∩ disk 4) X.pts := by
  have hu : Continuous Round.u := by unfold Round.u; simp only [squareSum02]; fun_prop
  obtain ⟨U,ho,eq⟩ := continuousOn_iff'.mp (smooth_ball s).continuousOn
    {y | Round.u y < 16/25} (isOpen_lt hu continuous_const)
  have h0 : (0 : V) ∈ disk 4 := ⟨fun _ _ => rfl,by norm_num [sq4]⟩
  have h : Round.u (ball s 0) < 16/25 := by
    rw [Round.u,squareSum02]
    change (amp (r 0) * (0:V) 0)^2 + (amp (r 0) * (0:V) 1)^2 < _
    norm_num
  refine ⟨U,ho,(eq.le ⟨h,h0⟩).1,?_⟩
  intro x hx
  have ht : Round.u (ball s x) < 16/25 := (eq.ge hx).1
  exact K.emb.maps (Round.ki_maps ⟨(ball_emb hs).maps hx.2,ht.le⟩)

theorem inverse_core (h : LeftInvOn g f X.pts) (k : f '' K.knot = K.knot) :
    g '' K.knot = K.knot := by
  calc
    g '' K.knot = g '' (f '' K.knot) := by rw [k]
    _ = K.knot := by
      rw [← image_comp,image_congr (show EqOn (g ∘ f) id K.knot from
        fun _ hx => h (K.knot_subset hx)),image_id]

end PairMotion

/-- Extend the comparison of two germs to an identification of the
entire parametrized disks by a self-diffeomorphism of the pair. -/
theorem OrientedBall.matching {s : ℝ} {X : Four} {K : Tubed X} {b d : V → V}
    (p : PairMotion) (compact : IsCompact (disk 4)) (hx : X.Closed) (hs : s^2 = 1)
    (eb : IsEmb b (disk 4) X.pts) (ed : IsEmb d (disk 4) X.pts)
    (hb : OrientedBall s K b) (hd : OrientedBall s K d) :
    ∃ f, IsDiff f X.pts X.pts ∧ f '' K.knot = K.knot ∧ EqOn (f ∘ b) d (disk 4) := by
  obtain ⟨H,U,ou,zu,pk,eu⟩ := hb.sense
  obtain ⟨G,W,ow,zw,qk,ew⟩ := hd.sense
  obtain ⟨C,oc,zc,hm⟩ := PairMotion.chart_near K hs
  obtain ⟨c,hc,hl,small⟩ := PairMotion.radius compact (oc.inter (ou.inter ow)) ⟨zc,zu,zw⟩
  obtain ⟨f,hf,fk,fit⟩ := p.shrink hx eb hb.cut hc hl
  obtain ⟨g,hg,gk,git⟩ := p.shrink hx ed hd.cut hc hl
  obtain ⟨l,el,lg,_⟩ := hg.inverse_exists
  obtain ⟨a,ea,ah,_⟩ := (H.diff (empty_subset _)).inverse_exists
  have hk : H.last '' K.knot = K.knot := pk 1 (right_mem_Icc.mpr zero_le_one)
  have gk' : G.last '' K.knot = K.knot := qk 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨l ∘ G.last ∘ a ∘ f,el.comp ((G.diff (empty_subset _)).comp (ea.comp hf)),?_,?_⟩
  · rw [image_comp,image_comp,image_comp,fk,PairMotion.inverse_core ah hk,gk',
      PairMotion.inverse_core lg gk]
  · intro x hx'
    obtain ⟨⟨hc',hu,hw⟩,hy⟩ := small x hx'
    have bu : b (c • x) = H.last (centerChart s K (c • x)) := eu ⟨hu,hy⟩
    have dw : d (c • x) = G.last (centerChart s K (c • x)) := ew ⟨hw,hy⟩
    simp only [comp_apply]
    rw [fit x hx',bu,ah (hm ⟨hc',hy⟩),← dw,← git x hx',lg (ed.maps hx')]

end Brunnian.KnotUnits
