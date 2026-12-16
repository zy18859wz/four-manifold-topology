module

public import Brunnian.Relative.MeridianComparison

/-!
# Radius and point choices for disk meridians

The first-coordinate circle used to read the disk spectrum can be moved
through the punctured tube to any positive normal radius and to any point
of the core disk. The comparison is via an explicit homotopy.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative
open Set Function KnotUnits Packing Partner
open scoped ContDiff

/-- A circle in one product disk tube, over the chosen core point z,
with any prescribed positive radius at most one. -/
def normalFiber (a : V → V) (r : ℝ) (z : V) (x : V) := a (pair 2 (r • x) z)

namespace NormalFiber
variable {r : ℝ} {z : V} {B : Four} {a : V → V}

theorem section_emb (pr : 0 < r) (lr : r ≤ 1) (hz : z ∈ disk 2) :
    IsEmb (fun x => pair 2 (r • x) z) (sphere 1) (block \ core) := by
  have c : ContDiff ℝ ∞ (fun x : V => (r • x,z)) := by fun_prop
  have d : ContDiff ℝ ∞ (fun u : V => r⁻¹ • left 2 u) := by
    have := left_smooth 2
    fun_prop
  refine ⟨?_,.of_contDiff ((pair_smooth 2).comp c),fun u => r⁻¹ • left 2 u,
    ?_,.of_contDiff d⟩
  · intro x hx
    have p : r • x ∈ plane 2 := plane_smul hx.1 r
    have e : squareSum 0 2 (pair 2 (r • x) z) = r ^ 2 := by
      rw [← left_sq,fst_pair p,squareSum_smul,hx.2,mul_one]
    have q : pair 2 (r • x) z ∈ block := by
      refine ⟨pair_plane hz.1,e.le.trans (by nlinarith),?_⟩
      rw [← Puncture.sq_right,snd_pair hz.1 (by decide)]
      exact hz.2
    exact ⟨q,(Puncture.del_core q).mpr ((sq_pos_of_pos pr).trans_eq e.symm)⟩
  · intro x hx
    change r⁻¹ • left 2 (pair 2 (r • x) z) = x
    have k : r • x ∈ plane 2 := plane_smul hx.1 r
    rw [fst_pair k,inv_smul_smul₀ pr.ne']

theorem homotopy (h : IsEmb a (block \ core) B.pts)
    (pr : 0 < r) (lr : r ≤ 1) (hz : z ∈ disk 2)
    {C : Body 1} (hC : C.pts = sphere 1)
    (hf : IsEmb a C.pts B.pts) (hg : IsEmb (normalFiber a r z) C.pts B.pts) :
    hf.map.Homotopic hg.map := by
  let R := fun t : unitInterval => (1-t.val)+t.val*r
  have rp (t : unitInterval) : 0 < R t := by
    dsimp [R]
    nlinarith [t.property.1,t.property.2]
  have rl (t : unitInterval) : R t ≤ 1 := by
    dsimp [R]
    nlinarith [t.property.1]
  have dz (t : unitInterval) : t.val • z ∈ disk 2 := by
    refine ⟨plane_smul hz.1 _,?_⟩
    rw [squareSum_smul]
    exact (mul_le_of_le_one_right (sq_nonneg _) hz.2).trans
      (by nlinarith [t.property.1,t.property.2])
  let J := fun p : unitInterval × C.pts => pair 2 (R p.1 • p.2.val) (p.1.val • z)
  have m (p : unitInterval × C.pts) : J p ∈ block \ core :=
    (section_emb (rp p.1) (rl p.1) (dz p.1)).maps (hC.le p.2.property)
  have hc : Continuous J := by
    have v : Continuous (fun p : unitInterval × C.pts =>
        (R p.1 • p.2.val,p.1.val • z)) := by unfold R; fun_prop
    exact (pair_smooth 2).continuous.comp v
  refine ⟨⟨⟨fun p => ⟨a (J p),h.maps (m p)⟩,?_⟩,?_,?_⟩⟩
  · exact (h.smooth.continuousOn.comp_continuous hc m).subtype_mk _
  · intro x
    apply Subtype.ext
    change a (J (0,x)) = a x.val
    apply congrArg a
    have e : pair 2 x.val 0 = x.val := by
      funext j
      by_cases l : j.val < 2
      · simp [pair,l]
      · simp [pair,l,(hC.le x.property).1 j (le_of_not_gt l)]
    simpa [J,R] using e
  · intro x
    apply Subtype.ext
    change a (J (1,x)) = normalFiber a r z x.val
    simp [normalFiber,J,R]

theorem represents (h : IsEmb a (block \ core) B.pts)
    (pr : 0 < r) (lr : r ≤ 1) (hz : z ∈ disk 2) (x : B.π) :
    Represents B (normalFiber a r z) x ↔ Represents B a x := by
  have u : IsEmb a (sphere 1) B.pts :=
    h.restrict MeridianComparison.circle_sub (fun _ hx => h.maps (MeridianComparison.circle_sub hx))
  have v : IsEmb (normalFiber a r z) (sphere 1) B.pts := h.comp (section_emb pr lr hz)
  constructor
  · rintro ⟨C,j,e,hC,hj,rfl⟩
    have f : IsEmb a C.pts B.pts := by rw [hC]; exact u
    have g : IsEmb (normalFiber a r z) C.pts B.pts := by rw [hC]; exact v
    have i : Induces C B (normalFiber a r z) j.π :=
      j.induced.congr (fun _ _ => congrFun hj _)
    exact ⟨C,⟨a,_,f,i.homotopic g f (homotopy h pr lr hz hC f g).symm⟩,e,hC,rfl,rfl⟩
  · rintro ⟨C,j,e,hC,hj,rfl⟩
    have f : IsEmb a C.pts B.pts := by rw [hC]; exact u
    have g : IsEmb (normalFiber a r z) C.pts B.pts := by rw [hC]; exact v
    have i : Induces C B a j.π := j.induced.congr (fun _ _ => congrFun hj _)
    exact ⟨C,⟨_,_,g,i.homotopic f g (homotopy h pr lr hz hC f g)⟩,e,hC,rfl,rfl⟩

end NormalFiber

variable {ι : Type} {L : ι → Region} {u : ι → V → V} {B : Four}

theorem DiskTubes.normal_fiber_iff (h : DiskTubes L u) (hB : B.pts = plus \ ⋃ i, L i)
    (i : ι) {r : ℝ} {z : V} (pr : 0 < r) (lr : r ≤ 1) (hz : z ∈ disk 2) (x : B.π) :
    Represents B (normalFiber (u i) r z) x ↔ Represents B (u i) x := by
  refine NormalFiber.represents ?_ pr lr hz x
  rw [hB]
  refine (h.emb i).restrict sdiff_subset ?_
  intro y hy
  refine ⟨(h.emb i).maps hy.1,fun hm => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  obtain ⟨w,hw,he⟩ := (h.center j).ge hj
  by_cases e : j = i
  · subst j
    exact hy.2 ((h.emb i).inj hw.1 hy.1 he ▸ hw)
  exact disjoint_left.mp (h.disjoint e) ⟨w,hw.1,he⟩ ⟨_,hy.1,rfl⟩

/-- The individual radii, points of the core disks, paths and signs are arbitrary. -/
theorem DiskNormalFormula.normal_fibers {m : ℕ} {p : Fin m → ℕ} {Z : Four}
    {L : Fin m → Region} {u : Fin m → V → V}
    (f : DiskNormalFormula L B Z p) (s : Emb Z B) (hs : s.f = id) (bs : Bijective s.π)
    (h : DiskTubes L u) (r : Fin m → ℝ) (z : Fin m → V)
    (pr : ∀ i, 0 < r i) (lr : ∀ i, r i ≤ 1) (hz : ∀ i, z i ∈ disk 2)
    (μ : Fin m → Z.π)
    (hm : ∀ i, Represents B (normalFiber (u i) (r i) (z i)) (s.π (μ i))) :
    cyclicSurgery Z = divisorPairs (fun i => Group.Abelianization.of (μ i)) p :=
  f.formula s hs bs u h μ fun i =>
    (h.normal_fiber_iff f.model i (pr i) (lr i) (hz i) _).mp (hm i)

end Brunnian.Relative
