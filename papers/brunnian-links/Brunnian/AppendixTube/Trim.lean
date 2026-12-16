module

public import Brunnian.AppendixTube.SmallTube

/-!
# Cutting at the smaller radii and recovering the seam

The smaller compact exterior is cut out by a possibly different
positive normal radius on each tube. A set meeting the tubes in a
single radial cylinder splits into its exterior portion and the
cylinder. Their common part is precisely its outer end.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Filter Appendix unitInterval

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

def smallOpen (i : Fin m) (r : ℝ) : Set (S (n+2)) :=
  T.map i '' (univ ×ˢ Metric.ball (0:ℂ) r)

def smallExterior (r : Fin m → ℝ) : Set (S (n+2)) := (⋃ i, T.smallOpen i (r i))ᶜ

def edge (i : Fin m) (r : ℝ) : Set (S (n+2)) :=
  range (fun u => T.map i (u,r • minus.val))

theorem smallOpen_sub (i : Fin m) (r : ℝ) : T.smallOpen i r ⊆ T.smallTube i r :=
  image_mono (prod_mono Subset.rfl Metric.ball_subset_closedBall)

theorem smallExterior_closed (r : Fin m → ℝ) : IsClosed (T.smallExterior r) :=
  (isOpen_iUnion (fun i => (T.op i).isOpenMap _
    (isOpen_univ.prod (Metric.isOpen_ball (x := (0:ℂ)) (ε := r i))))).isClosed_compl

theorem smallExterior_iff (r : Fin m → ℝ) (i : Fin m) (p : S n × ℂ) :
    T.map i p ∈ T.smallExterior r ↔ r i ≤ ‖p.2‖ := by
  constructor
  · intro h
    exact le_of_not_gt fun a => h (mem_iUnion.mpr
      ⟨i,p,⟨mem_univ _,mem_ball_zero_iff.mpr a⟩,rfl⟩)
  intro h e
  obtain ⟨j,q,hq,b⟩ := mem_iUnion.mp e
  obtain ⟨rfl,rfl⟩ := T.joint b
  exact h.not_gt (mem_ball_zero_iff.mp hq.2)

theorem initialRay_closed (i : Fin m) (r : ℝ) : IsClosed (T.initialRay i r) :=
  ((isClosed_le continuous_snd.subtype_val continuous_const).isCompact.image
    (T.radial i minus).continuous).isClosed

theorem edge_connected (hn : 1 ≤ n) (i : Fin m) (r : ℝ) : IsConnected (T.edge i r) := by
  have hr : 1 < Module.rank ℝ (E (n+1)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n+1 by omega)
  let _ : ConnectedSpace (S n) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hr 0 zero_le_one)
  exact isConnected_range ((T.op i).continuous.comp (continuous_id.prodMk continuous_const))

variable {r : Fin m → ℝ} {i : Fin m} {V : Set (S (n+2))}

theorem end_intersection (hr : 0 ≤ r i) (hi : r i ≤ 1) :
    T.initialRay i (r i) ∩ T.smallExterior r = T.edge i (r i) := by
  ext y
  constructor
  · rintro ⟨⟨⟨u,t⟩,ht,rfl⟩,a⟩
    have b := (T.smallExterior_iff r i (u,t.val • minus.val)).mp a
    have e : t.val = r i := le_antisymm ht (b.trans_eq (radius minus t))
    exact ⟨u,congrArg (fun z : ℝ => T.map i (u,z • minus.val)) e.symm⟩
  rintro ⟨u,rfl⟩
  let t : I := ⟨r i,hr,hi⟩
  exact ⟨⟨(u,t),le_refl (r i),rfl⟩,(T.smallExterior_iff r i _).mpr (radius minus t).ge⟩

theorem rejoin (e : V ∩ T.smallTube i (r i) = T.initialRay i (r i))
    (d : ∀ j, j ≠ i → Disjoint V (T.smallTube j (r j))) :
    V = V ∩ T.smallExterior r ∪ T.initialRay i (r i) := by
  rw [← e]
  refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
  intro y hy
  by_cases k : y ∈ ⋃ j, T.smallOpen j (r j)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp k
    have s := T.smallOpen_sub j _ hj
    have a : j = i := by_contra fun u => disjoint_left.mp (d j u) hy s
    exact Or.inr ⟨hy,a ▸ s⟩
  exact Or.inl ⟨hy,k⟩

theorem seam (hr : 0 ≤ r i) (hi : r i ≤ 1)
    (e : V ∩ T.smallTube i (r i) = T.initialRay i (r i)) :
    V ∩ T.smallExterior r ∩ T.initialRay i (r i) = T.edge i (r i) := by
  have sub : T.initialRay i (r i) ⊆ V := e ▸ inter_subset_left
  rw [inter_right_comm,inter_eq_self_of_subset_right sub,T.end_intersection hr hi]

end Brunnian.AppendixTube.Tubes
