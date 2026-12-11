import SurfaceConcordance.InsertDiskCoordinates
import SurfaceConcordance.InsertDiskInputs

/-! Construct pinch maps inside any specified open neighbourhood. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Geometric Metric Topology Set
open scoped Manifold ContDiff Classical
variable {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] [CompactSpace T]
    (c : Chart T) (sc : SmoothChart c)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [T2Space S]
    [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S]
include sc

set_option maxHeartbeats 600000 in
theorem pinch_inside (x : S × I) (ht : 0 < x.2 ∧ x.2 < 1)
    (O : Set (S × I)) (op : IsOpen O) (mem : x ∈ O) :
    ∃ P : Pinch S c, P.x = x ∧ x ∈ P.j.source ∧ P.j.source ⊆ O ∧
      ∀ z ∉ O, P.d z = z := by
  obtain ⟨a,ha,ax⟩ := exists_between ht.1
  obtain ⟨b,xb,hb⟩ := exists_between ht.2
  obtain ⟨j,src,sub,center,sm,si⟩ := External.interior_coordinates (cyl 2) 3
    (by simp [Module.finrank_prod,Euc]) x (cylInterior _ ht)
    (O ∩ Prod.snd ⁻¹' Ioo a b) (op.inter (isOpen_Ioo.preimage continuous_snd)) ⟨mem,ax,xb⟩
  obtain ⟨l,ls,lt,lf,li⟩ := Disk.inner_chart c sc j src sm si
  obtain ⟨sph,same,pole⟩ := Disk.at_infinity c l lt
  obtain ⟨d,fix,maps,collapse,inj⟩ := Disk.collapse_exists j src
  rw [← ls,center] at collapse
  rw [← ls] at inj
  have subl : l.source ⊆ j.target := by
    rw [ls]
    rintro _ ⟨v,_,rfl⟩
    exact j.map_source (by rw [src]; trivial)
  have bottom : ∀ᶠ t in 𝓝 (0:I), ∀ z, d (z,t) = (z,t) := by
    filter_upwards [gt_mem_nhds ha] with t h z
    exact fix _ fun hz => (not_lt_of_ge h.le) (sub hz).2.1
  have top : ∀ᶠ t in 𝓝 (1:I), ∀ z, d (z,t) = (z,t) := by
    filter_upwards [lt_mem_nhds hb] with t h z
    exact fix _ fun hz => (not_lt_of_ge h.le) (sub hz).2.2
  have int (u : S × I) (p : 0 < u.2) (q : u.2 < 1) : 0 < (d u).2 ∧ (d u).2 < 1 := by
    by_cases h : u ∈ j.target
    · exact ⟨ha.trans (sub (maps h)).2.1,lt_trans (sub (maps h)).2.2 hb⟩
    · rw [fix _ h]; exact ⟨p,q⟩
  refine ⟨⟨x,ht,d,sph,l,same,pole,lt,lf,li,collapse,inj,bottom,top,int⟩,rfl,?_,
    fun _ hz => (sub (subl hz)).1,fun z hz => fix z (fun h => hz (sub h).1)⟩
  change x ∈ l.source
  rw [ls]
  exact ⟨0,mem_ball_self zero_lt_one,center⟩

theorem exists_pinch (x : S × I) (ht : 0 < x.2 ∧ x.2 < 1) :
    ∃ P : Pinch S c, P.x = x := by
  obtain ⟨P,h,_⟩ := pinch_inside c sc x ht univ isOpen_univ (mem_univ _)
  exact ⟨P,h⟩

end SurfaceConcordance.Sphere
