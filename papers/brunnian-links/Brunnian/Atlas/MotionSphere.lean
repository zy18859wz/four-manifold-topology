module

public import Brunnian.Atlas.MotionModels
public import Brunnian.Partner.Ball
public import Brunnian.Partner.SphereBodies

/-!
# Sphere systems and disjoint spanning balls in an atlas

The domain models are the ordinary two-sphere and closed three-ball.
A spanning ball maps the whole boundary in its atlas to the marked set.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function SphericalCharts

variable {n : ℕ} {E : Type} [TopologicalSpace E] {ι : Type}

namespace Atlas

def roundBody (d : ℕ) (hd : 1 ≤ d) (hu : d < 10) : Body d where
  pts := sphere d
  base := ⟨(path_sphere hd hu).nonempty.choose,(path_sphere hd hu).nonempty.choose_spec⟩
  pc := isPathConnected_iff_pathConnectedSpace.mp (path_sphere hd hu)
  manifold := of_inside hd hu.le (interior_sphere hu)

def ballBody : Body 3 where
  pts := disk 3
  base := ⟨(path_disk 3).nonempty.choose,(path_disk 3).nonempty.choose_spec⟩
  pc := isPathConnected_iff_pathConnectedSpace.mp (path_disk 3)
  manifold := manifold_disk (by decide) (by decide)

def twoSphere : Atlas 2 (sphere 2) := native (roundBody 2 (by decide) (by decide))
def threeBall : Atlas 3 (disk 3) := native ballBody
def fourSphere : Atlas 4 (sphere 4) := native (roundBody 4 (by decide) (by decide))

/-- The ambient smooth structure is that of the standard four-sphere. -/
def IsFourSphere (A : Atlas 4 E) : Prop :=
  ∃ f, fourSphere.Diffeomorphism A f univ univ

structure SphereSystem (A : Atlas n E) (L : ι → Set E) : Prop where
  spheres : ∀ i, ∃ f, twoSphere.Diffeomorphism A f univ (L i)
  disjoint : Pairwise (fun i j => Disjoint (L i) (L j))

/-- Disjoint smooth embeddings of closed three-balls with prescribed boundaries. -/
def Spanned (A : Atlas n E) (L : ι → Set E) : Prop :=
  ∃ b : ι → disk 3 → E, (∀ i, threeBall.Embedding A (b i) univ univ) ∧
    Pairwise (fun i j => Disjoint (b i '' univ) (b j '' univ)) ∧
    ∀ i, b i '' threeBall.boundary = L i

end Atlas

namespace Realization

def twoSphere : Realization Atlas.twoSphere :=
  native (Atlas.roundBody 2 (by decide) (by decide))

def threeBall : Realization Atlas.threeBall := native Atlas.ballBody

def fourSphere : Realization Atlas.fourSphere :=
  native (Atlas.roundBody 4 (by decide) (by decide))

theorem threeBall_boundary : threeBall.point '' Atlas.threeBall.boundary = sphere 2 :=
  threeBall.boundary.trans (edge_disk 2)

variable {A : Atlas n E} (P : Realization A)

theorem isFourSphere_iff {A : Atlas 4 E} (P : Realization A) :
    A.IsFourSphere ↔ Diffeomorphic (sphere 4) P.body.pts := by
  have h := fourSphere.compare P univ univ
  rw [fourSphere.full,P.full] at h
  exact h

theorem sphereSystem_iff (L : ι → Set E) :
    A.SphereSystem L ↔ Brunnian.SphereSystem (P.marks L) P.body.pts := by
  have key (i : ι) : (∃ f, Atlas.twoSphere.Diffeomorphism A f univ (L i)) ↔
      Diffeomorphic (sphere 2) (P.marks L i) := by
    have h := twoSphere.compare P univ (L i)
    rw [twoSphere.full] at h
    exact h
  constructor
  · intro h
    exact ⟨P.marks_subset L,fun i => (key i).mp (h.spheres i),
      fun _ _ e => (disjoint_image_iff P.inj).mpr (h.disjoint e)⟩
  · intro h
    exact ⟨fun i => (key i).mpr (h.spheres i),
      fun _ _ e => (disjoint_image_iff P.inj).mp (h.disjoint e)⟩

theorem spanning_iff {b : ι → disk 3 → E} {a : ι → V → V}
    (h : ∀ i x, a i (threeBall.point x) = P.point (b i x)) (L : ι → Set E) :
    ((∀ i, Atlas.threeBall.Embedding A (b i) univ univ) ∧
      Pairwise (fun i j => Disjoint (b i '' univ) (b j '' univ)) ∧
      ∀ i, b i '' Atlas.threeBall.boundary = L i) ↔
    ((∀ i, IsEmb (a i) (disk 3) P.body.pts) ∧
      Pairwise (fun i j => Disjoint (a i '' disk 3) (a j '' disk 3)) ∧
      ∀ i, a i '' sphere 2 = P.marks L i) := by
  have e (i : ι) : a i '' disk 3 = P.point '' (b i '' univ) := by
    have he := threeBall.image_eq P (s := univ) (fun x _ => h i x)
    rw [threeBall.full] at he
    exact he
  apply and_congr
  · refine forall_congr' (fun i => ?_)
    have he := threeBall.emb_iff P (s := univ) (t := univ) (fun x _ => h i x)
    rw [threeBall.full,P.full] at he
    exact he
  apply and_congr
  · simp only [Pairwise,e,disjoint_image_iff P.inj]
  · refine forall_congr' (fun i => ?_)
    rw [← threeBall_boundary]
    exact threeBall.mark_iff P (h i) _ _

theorem spanned_iff (L : ι → Set E) :
    A.Spanned L ↔ Brunnian.Spanned (P.marks L) P.body.pts := by
  constructor
  · rintro ⟨b,hb⟩
    let a (i : ι) := threeBall.express P (b i)
    have h (i : ι) (x : disk 3) : a i (threeBall.point x) = P.point (b i x) :=
      threeBall.express_apply P (b i) x
    exact ⟨a,(P.spanning_iff h L).mp hb⟩
  · rintro ⟨a,ha⟩
    have ex (i : ι) := threeBall.recover_map P (a := a i) (ha.1 i).maps
    choose b h using ex
    exact ⟨b,(P.spanning_iff h L).mpr ha⟩

theorem change_spanned_iff (Q : Realization A) (L : ι → Set E) :
    Brunnian.Spanned (P.marks L) P.body.pts ↔ Brunnian.Spanned (Q.marks L) Q.body.pts :=
  (P.spanned_iff L).symm.trans (Q.spanned_iff L)

theorem change_sphereSystem_iff (Q : Realization A) (L : ι → Set E) :
    Brunnian.SphereSystem (P.marks L) P.body.pts ↔
      Brunnian.SphereSystem (Q.marks L) Q.body.pts :=
  (P.sphereSystem_iff L).symm.trans (Q.sphereSystem_iff L)

end Realization
end Brunnian.Classifying
