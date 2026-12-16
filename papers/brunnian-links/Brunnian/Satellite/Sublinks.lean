module

public import Brunnian.Satellite.Unmarked

/-!
# Deletion before choosing tubular coordinates

Take the axis in the literal open complement. The resulting sublink is
specified only by its components. Its compact exterior and ordinary
surgery can use independent tubular coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} [Finite ι] {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι}

theorem Excluded.change_coordinates (h : Excluded D) (P : RecognitionInputs)
    (e : D.L = U.L) : Excluded U := by
  obtain ⟨a⟩ := LinkData.change_coordinates P e
  exact ⟨fun f => h.exterior (f.congr a.exterior.diffeomorphic),
    fun f => h.complement (f.congr a.complement.diffeomorphic),
    fun f => h.surgery (f.congr a.surgery.diffeomorphic)⟩

theorem Presented.sublink (s : Presented K w U D) (P : RecognitionInputs)
    (G : AxisInputs) (round : M.pts = sphere 4) (A : Set ι) :
    ∃ (V W : LinkData A) (T : Satellite K (retain A w) V W),
      V.L = (fun j => U.L j.val) ∧ W.L = (fun j => D.L j.val) ∧
      T.t = s.t ∧ T.f = s.f := by
  obtain ⟨U',D',S,eu,ed,et,ef⟩ := s.adapt G round
  obtain ⟨V,hv⟩ := U'.sublink P.link A
  obtain ⟨W,hw⟩ := D'.sublink P.link A
  obtain ⟨T,tt,tf⟩ := S.deleted P (fun j => congrFun hv j) (fun j => congrFun hw j)
  refine ⟨V,W,T,?_,?_,tt.trans et,tf.trans ef⟩
  · rw [← eu]
    funext j
    simp only [LinkData.L,hv]
  · rw [← ed]
    funext j
    simp only [LinkData.L,hw]

/-- The trivial-word implication requires no companion group condition. -/
theorem Presented.trivial (s : Presented K w U D) (P : RecognitionInputs)
    (Q : AvoidanceInputs) (G : AxisInputs) (round : M.pts = sphere 4)
    {A : Set ι} (hw : retain A w = 1) :
    Isotopic true (sphere 4) ∅ (fun j : A => D.L j.val) (fun j => U.L j.val) := by
  obtain ⟨V,W,T,hv,hd,_⟩ := s.sublink P G round A
  rw [← hv,← hd]
  exact T.unlink_of_trivial Q hw

theorem Presented.nontrivial (s : Presented K w U D) (P : RecognitionInputs)
    (G : AxisInputs) (E : EssentialInputs)
    {A : Set ι} (hw : retain A w ≠ 1) (h : Hypothesis11 K)
    (L : LinkData A) (e : ∀ j : A, L.L j = D.L j.val) : Excluded L := by
  obtain ⟨V,W,T,_,hd,_⟩ := s.sublink P G h.1 A
  exact (T.exclude G E h hw).change_coordinates P (hd.trans (funext e).symm)

end Brunnian
