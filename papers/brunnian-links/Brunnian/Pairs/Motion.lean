module

public import Brunnian.Pairs.Main
public import Brunnian.Pairs.Isotopy
public import Brunnian.Units.PairMotion

/-!
# Matching the cutting charts by a marked ambient isotopy

At each time the trace equation identifies exactly the same material
points with the marked surface. Their velocity is tangent. At the moving
boundary the simultaneous chart established for an arbitrary cutting
ball applies separately at every time.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

theorem Pairs.ball_track {X : Four} (cx : X.Closed) {J : Region} (j : SmoothCore J X.pts)
    {F : ℝ × V → V} (sm : SmoothOn F (TrackSpace (disk 4)))
    (e : ∀ t ∈ Times, IsEmb (fun x => F (t,x)) (disk 4) X.pts)
    (cut : ∀ t ∈ Times, ∀ x ∈ disk 4, F (t,x) ∈ J ↔ x 0 = 0 ∧ x 1 = 0) :
    Extension.MarkedTrack 4 4 2 (disk 4) X.pts J F := by
  constructor
  · intro x hx t ht
    exact (cut t ht x hx).trans (cut 0 (left_mem_Icc.mpr zero_le_one) x hx).symm
  · intro x hx t ht h
    exact Extension.marked_velocity sm hx ht (j.interior.ge h)
      (fun u hu => (cut u hu x hx).mpr ((cut t ht x hx).mp h))
  · exact fun _ _ _ => rfl
  · intro t ht x hx h
    exact transverse_ball cx j (e t ht) (cut t ht) ((edge_disk 3).le hx) h

/-- A marked smooth isotopy matching every parameter throughout the
track. PairMotion needs only the diffeomorphism at its endpoint. -/
theorem Pairs.ball_isotopy (s : SupportedMarkedIsotopyExtension)
    {X : Four} (cx : X.Closed) {J : Region} (j : SmoothCore J X.pts)
    {F : ℝ × V → V} (sm : SmoothOn F (TrackSpace (disk 4)))
    (e : ∀ t ∈ Times, IsEmb (fun x => F (t,x)) (disk 4) X.pts)
    (cut : ∀ t ∈ Times, ∀ x ∈ disk 4, F (t,x) ∈ J ↔ x 0 = 0 ∧ x 1 = 0) :
    ∃ H : Motion true X.pts ∅,
      (∀ t ∈ Times, ∀ x ∈ disk 4, H.F (t,F (0,x)) = (t,F (t,x))) ∧
      ∀ t ∈ Times, (fun y => (H.F (t,y)).2) '' J = J := by
  obtain ⟨A,hA⟩ := body_of_path (manifold_disk (n := 4) (by decide) (by decide))
    (SphericalCharts.path_disk _)
  have ca : A.Compact := by rw [Body.Compact,hA]; exact Relative.compact_disk _
  have sub := j.subset.trans (Body.int_eq_of_closed cx).ge
  have p := s (X := X) ca (by decide : 1 ≤ 2) (by decide)
    j.compact.isClosed sub j.interior isOpen_univ (F := fun _ : Unit => F)
  rw [hA] at p
  obtain ⟨_,_,_,H,a,b⟩ := p (fun _ => sm)
    (fun t ht => ⟨fun _ => e t ht,fun _ _ ne => False.elim (ne rfl)⟩)
    (fun _ => ball_track cx j sm e cut)
    (fun _ _ hx => Or.inr ⟨fun _ _ => trivial,Or.inl
      (fun t ht => (Body.int_eq_of_closed cx).ge ((e t ht).maps hx))⟩)
  exact ⟨H.relax (empty_subset _),fun t ht => a t ht (),b⟩

theorem standard_pair_motion (s : SupportedMarkedIsotopyExtension) : PairMotion := by
  intro X cx J j F sm e cut
  obtain ⟨H,a,b⟩ := Pairs.ball_isotopy s cx j sm e cut
  have ht : (1 : ℝ) ∈ Times := right_mem_Icc.mpr zero_le_one
  exact ⟨H.last,H.diff (empty_subset _),b 1 ht,
    fun x hx => congrArg Prod.snd (a 1 ht x hx)⟩

end Brunnian
