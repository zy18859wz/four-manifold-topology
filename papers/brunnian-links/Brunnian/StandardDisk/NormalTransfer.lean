module

public import Brunnian.StandardDisk.Charts
public import Brunnian.StandardDisk.NormalCircle

/-!
# Transport of actual normal circles

A single circle comparison allows any whisker, orientation, point of
the disk, and positive radius. All equalities here are in fundamental
groups before abelianization.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function CategoryTheory FundamentalGroupoid
open Appendix (E S LocalGenerator)
open StandardSphere (pad)

variable {m : ℕ} {L : Link m} {u : Fin m → E 4 → E 4} {v : Fin m → V → V}
    {a f : V → V} {M : Four}

theorem represents_circle (h : IsEmb f (sphere 1) M.pts) (x : M.π) :
    Brunnian.Represents M f x ↔ LocalGenerator h.map M.base x := by
  constructor
  · rintro ⟨⟨A,b,p,d⟩,j,e,eq,hj,k⟩
    change A = sphere 1 at eq
    subst A
    obtain ⟨g,hg,q,t⟩ := j.induced
    have eg : g = h.map := ContinuousMap.ext fun y =>
      Subtype.ext ((hg y).trans (congrFun hj y.val))
    subst g
    exact ⟨b,e,q,(t _).trans k⟩
  · rintro ⟨b,e,a,k⟩
    let _ : PathConnectedSpace ↥(sphere 1) := CircleMap.model.pc
    let D : Body 1 := ⟨sphere 1,b,CircleMap.model.manifold⟩
    let φ : D.π →* M.π := a.conj.toMonoidHom.comp ((FundamentalGroupoid.map h.map).mapEnd _)
    have d : Induces D M f φ := ⟨h.map,fun _ => rfl,a,fun _ => rfl⟩
    exact ⟨D,⟨f,φ,h,d⟩,e,rfl,rfl,k⟩

theorem circle_iff {X : Type} [TopologicalSpace X] {x : X}
    {y : FundamentalGroup X x} (f : C(↥(sphere 1),X)) :
    LocalGenerator f x y ↔ LocalGenerator (f.comp
      ⟨StandardSphere.homeo (by decide : 1 < 10),(StandardSphere.homeo
        (by decide : 1 < 10)).continuous⟩) x y := by
  let e := StandardSphere.homeo (by decide : 1 < 10)
  let _ : PathConnectedSpace ↥(sphere 1) := CircleMap.model.pc
  let _ := e.symm.pathConnectedSpace
  let b := e.symm CircleMap.start
  exact (LocalGenerator.precomp_iff f ⟨e,e.continuous⟩ b (LocalGenerator.paths _)
    (LocalGenerator.paths _) (Appendix.induced e b).bijective).symm

theorem normal_emb {X : Fin m → Region} (h : Relative.DiskTubes X v)
    (e : M.pts = Relative.plus \ ⋃ i, X i) (i : Fin m) (r : Radius) (z : B 2) :
    IsEmb (Relative.normalFiber (v i) r.val (point z)) (sphere 1) M.pts := by
  have q : IsEmb (v i) (Relative.block \ Relative.core) M.pts := by
    rw [e]
    refine (h.emb i).restrict sdiff_subset ?_
    intro y hy
    refine ⟨(h.emb i).maps hy.1,?_⟩
    intro t
    obtain ⟨j,hj⟩ := mem_iUnion.mp t
    obtain ⟨w,hw,ew⟩ := (h.center j).ge hj
    by_cases a : j = i
    · subst j
      exact hy.2 ((h.emb i).inj hw.1 hy.1 ew ▸ hw)
    exact disjoint_left.mp (h.disjoint a) ⟨_,hw.1,ew⟩ ⟨_,hy.1,rfl⟩
  exact q.comp (Relative.NormalFiber.section_emb r.property.1 r.property.2 (point_mem (by decide) z))

theorem TubeChart.represents_iff (h : TubeChart a u v) (hu : Tubes L u)
    (p : Regular L.punctured) (ha : IsDiff a (pad 4 '' L.punctured) M.pts)
    {x : L.punctured} (b : (p.model ha).Basing x) (i : Fin m) (r : Radius) (z : B 2) (y : M.π) :
    Brunnian.Represents M (v i) y ↔
      LocalGenerator (hu.normalCircle i r z) x ((p.model ha).basedLoops b y) := by
  let Q := p.model ha
  have e := ha.image.symm.trans (L.punctured_chart h.chart).image
  have hv := h.tubes_iff.mpr hu
  have d := normal_emb hv e i r z
  let c := StandardSphere.homeo (by decide : 1 < 10)
  have eq : (⟨Q.identify,Q.identify.continuous⟩ : C(M.pts,L.punctured)).comp
      (d.map.comp ⟨c,c.continuous⟩) = hu.normalCircle i r z := by
    apply ContinuousMap.ext
    intro t
    apply Q.inj
    change Q.point (Q.identify (d.map (c t))) = _
    exact (congrArg Subtype.val (Q.identify.symm_apply_apply (d.map (c t)))).trans (by
    change v i (Packing.pair 2 (r.val • StandardSphere.point t) (point z)) =
      a (pad 4 (u i (normalPoint r z t)))
    rw [← pad_normalPoint,h.same i _ (normalPoint_mem r z t).1])
  rw [← hv.normal_fiber_iff e i r.property.1 r.property.2 (point_mem (by decide) z),
    represents_circle d,circle_iff]
  refine (LocalGenerator.postcomp_iff _ Q.identify).trans ?_
  erw [eq]
  exact LocalGenerator.whisker_iff _ b

end Brunnian.StandardDisk
