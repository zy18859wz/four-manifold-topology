module

public import Brunnian.Background.Tubes
public import Brunnian.Satellite.Orientation
public import Brunnian.Partner.LinkCut
public import Brunnian.Geometry.SmallBall
public import Brunnian.Geometry.InsideConnected

/-!
# Ordered disk isotopy and signs

The classical input is a simultaneous version of the parametrized disk
theorem. For a full-dimensional disk we detect its orientation at the
center using actual derivatives of coordinate diameters. In positive
codimension the full parametrization can always be matched. We deduce
the image and support statements needed in the link applications.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function SphericalCharts KnotUnits
open scoped ContDiff

namespace Disks

def axis {n : ℕ} (i : Fin n) : V := fun j => if j.val = i.val then 1 else 0

def frame (n : ℕ) (a : V → V) (i : Fin n) : V :=
  deriv (fun t : ℝ => a (t • axis i)) 0

/-- Orientation test for full-dimensional disks. The alternating form
is continuous and nowhere zero on the tangent spaces. The two induced
oriented frames have the same sign in this orientation. -/
def SameSign (n : ℕ) (X : Region) (a b : V → V) : Prop :=
  ∃ Ω : V → AlternatingMap ℝ V ℝ (Fin n),
    (∀ v, ContinuousOn (fun x => Ω x v) (inside n X)) ∧
    (∀ x ∈ inside n X, ∃ v, (∀ i, Velocity X x (v i)) ∧ Ω x v ≠ 0) ∧
    0 < Ω (a 0) (frame n a) * Ω (b 0) (frame n b)

/-- Hirsch, Differential Topology, Chapter 8 §§1,3, for finitely many
ordered disks. The isotopy is supported in a chosen open submanifold.
A change of sign is allowed only in full dimension and only without a
common orientation test. The compact support also keeps the boundary
of the ambient manifold fixed. -/
def Parametrized : Prop :=
  ∀ {n k : ℕ} {X : Body n}, 2 ≤ n → 1 ≤ k → k ≤ n →
    ∀ {U : Region}, IsOpen U → IsConnected (inside n X.pts ∩ U) →
    ∀ {ι : Type} [Finite ι] {a b : ι → V → V},
      Curve.System (disk k) (inside n X.pts ∩ U) a →
      Curve.System (disk k) (inside n X.pts ∩ U) b →
      ∃ C : Region, IsCompact C ∧ C ⊆ inside n X.pts ∩ U ∧
        ∃ H : Motion true X.pts (X.pts \ C), ∀ i,
          EqOn (H.last ∘ a i) (b i) (disk k) ∨
          (k = n ∧ ¬ SameSign n X.pts (a i) (b i) ∧
            EqOn (H.last ∘ a i) (b i ∘ NormalChart.mirror) (disk k))

variable {n k : ℕ} {X : Body n} {ι : Type} [Finite ι] {a b : ι → V → V}

theorem ordered (D : Parametrized) (hn : 2 ≤ n)
    (ha : Curve.System (disk n) (inside n X.pts) a)
    (hb : Curve.System (disk n) (inside n X.pts) b)
    (sign : ∀ i, SameSign n X.pts (a i) (b i)) :
    ∃ C : Region, IsCompact C ∧ C ⊆ inside n X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C), ∀ i, EqOn (H.last ∘ a i) (b i) (disk n) := by
  have p := D (X := X) (k := n) hn (by omega) le_rfl isOpen_univ
  rw [inter_univ] at p
  obtain ⟨C,hC,sub,H,h⟩ := p X.connected_inside ha hb
  exact ⟨C,hC,sub,H,fun i => (h i).resolve_right fun t => t.2.1 (sign i)⟩

theorem lower (D : Parametrized) (hk : 1 ≤ k) (l : k < n)
    (ha : Curve.System (disk k) (inside n X.pts) a)
    (hb : Curve.System (disk k) (inside n X.pts) b) :
    ∃ C : Region, IsCompact C ∧ C ⊆ inside n X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C), ∀ i, EqOn (H.last ∘ a i) (b i) (disk k) := by
  have p := D (X := X) (by omega) hk l.le isOpen_univ
  rw [inter_univ] at p
  obtain ⟨C,hC,sub,H,h⟩ := p X.connected_inside ha hb
  exact ⟨C,hC,sub,H,fun i => (h i).resolve_right fun t => l.ne t.1⟩

theorem system_one {A Y : Region} {a : V → V} (ha : IsEmb a A Y) :
    Curve.System A Y (fun _ : Unit => a) := ⟨fun _ => ha,fun _ _ h => (h rfl).elim⟩

theorem standard_disks_move (D : Parametrized) : DiskIsotopy := by
  intro ι _ f g hf hg df dg
  obtain ⟨S,hS,c⟩ := sphere_body (n := 4) (by decide) (by decide)
  have h := lower (X := S) (k := 3) D (by decide) (by decide)
    (a := f) (b := g)
  rw [Body.int_eq_of_closed c,hS] at h
  obtain ⟨C,_,_,H,e⟩ := h ⟨hf,df⟩ ⟨hg,dg⟩
  refine ⟨H.relax (empty_subset _),fun i => ?_⟩
  rw [← image_comp]
  exact image_congr (e i)

theorem standard_signs (D : Parametrized) : DiskSigns := by
  intro a b ha hb
  obtain ⟨S,hS,c⟩ := sphere_body (n := 4) (by decide) (by decide)
  have h := D (X := S) (k := 4) (by decide) (by decide) le_rfl isOpen_univ
  rw [Body.int_eq_of_closed c,inter_univ,hS] at h
  obtain ⟨C,_,_,H,e⟩ := h (hS ▸ S.isConnected) (system_one ha) (system_one hb)
  exact ⟨H.relax (empty_subset _),(e ()).imp_right fun t => t.2.2⟩

/-- Move a ball away from a finite fixed system of belt spheres.
The available open set can be arbitrarily small. -/
theorem standard_ball_motion (D : Parametrized) : Basis.BallMotion := by
  intro M hM κ _ v tv f hf away W hW hw sep
  let L := ⋃ i, v i '' belt
  have hL : IsCompact L := isCompact_iUnion fun i =>
    compact_belt.image_of_continuousOn ((tv.emb i).smooth.continuousOn.mono belt_subset_cap)
  have hi : int4 M.pts = M.pts := Body.int_eq_of_closed hM
  obtain ⟨_,O,_,hO,_⟩ := standard_link_cut hM tv
  have conn : IsConnected (inside 4 M.pts ∩ Lᶜ) := by
    rw [Body.int_eq_of_closed hM]
    change IsConnected (M.pts \ ⋃ i, v i '' belt)
    rw [← hO]
    exact O.isConnected
  obtain ⟨g,hg⟩ := small_ball (X := M.pts) hW (by rw [hi]; exact hw)
  have a : IsEmb f (disk 4) (int4 M.pts ∩ Lᶜ) := by
    refine hf.restrict Subset.rfl (fun x hx => ⟨hf.maps hx,?_⟩)
    intro h
    obtain ⟨i,t⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (away i) ⟨x,hx,rfl⟩ t
  have b : IsEmb g (disk 4) (int4 M.pts ∩ Lᶜ) := by
    refine hg.restrict Subset.rfl (fun x hx => ⟨hi.ge (hg.maps hx).2,?_⟩)
    intro h
    obtain ⟨i,t⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (sep i) (hg.maps hx).1 t
  obtain ⟨C,_,sub,H,e⟩ := D (X := M) (k := 4) (by decide) (by decide) le_rfl
    hL.isClosed.isOpen_compl conn (system_one a) (system_one b)
  refine ⟨_,H.diff sdiff_subset,fun j => H.last_fixed.mono ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨tv.maps j hx.1,fun h => (sub h).2 (mem_iUnion.mpr ⟨j,x,hx,rfl⟩)⟩
  · rw [← image_comp]
    rcases e () with e|⟨_,_,e⟩
    · rw [image_congr e]
      exact hg.maps.image_subset.trans inter_subset_left
    · rw [image_congr e,image_comp]
      have m : MapsTo NormalChart.mirror (disk 4) (disk 4) := by
        intro x hx
        refine ⟨fun i hi => ?_,?_⟩
        · simp [NormalChart.mirror,show i ≠ 0 by omega,hx.1 i hi]
        · simpa [NormalChart.mirror,Stereo.sq4] using hx.2
      exact (image_mono m.image_subset).trans (hg.maps.image_subset.trans inter_subset_left)

end Disks

/-- Simultaneous parametrized ambient isotopy in a connected oriented
smooth four-manifold. Orientations are measured by the two frames at
the centers. A compact subset of the interior supports all times. -/
theorem ordered_ball_isotopy (D : Disks.Parametrized) {X : Four}
    (Ω : Orientation X.pts)
    {ι : Type} [Finite ι] {a b : ι → V → V}
    (ha : Curve.System (disk 4) (int4 X.pts) a) (hb : Curve.System (disk 4) (int4 X.pts) b)
    (sign : ∀ i, 0 < Ω.volume (a i 0) (Disks.frame 4 (a i)) *
      Ω.volume (b i 0) (Disks.frame 4 (b i))) :
    ∃ C : Region, IsCompact C ∧ C ⊆ int4 X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C), ∀ i, EqOn (H.last ∘ a i) (b i) (disk 4) :=
  Disks.ordered (X := X) D (by decide) ha hb
    (fun i => ⟨Ω.volume,Ω.continuous,Ω.nonzero,sign i⟩)

end Brunnian
