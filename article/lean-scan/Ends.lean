import Scan

/-! One scan, all the endpoints. The functions D and k index the successive
states and cumulative counts on a trace. Only the current state is live. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1200000

def clockOf (r : Path) : Path := fun i => 1 / (gainAt r i)^2

def reading (r q : Path) (z : ℝ) (i : ℕ) (D : Deck) : ℝ :=
  state r q 0 z i - gainAt r i * D.c

structure Stream (X S : Path) (B : ℝ) (n : ℕ) (D : ℕ → Deck) (k : ℕ → ℕ) : Prop where
  initial : D 0 = openDeck (S 0)
  free : k 0 = 0
  progress : ∀ i < n, ∃ j, Step (X i) (X (i+1)) (S (i+1)) (S (i+1)+B)
    (D i) (D (i+1)) j ∧ k (i+1) = k i + j

theorem stream_run {X S : Path} {B : ℝ} {n D k} (h : Stream X S B n D k) :
    ∀ i ≤ n, Run X S B i (D i) (k i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.initial,h.free]; exact .start
  | succ i ih =>
    intro l
    obtain ⟨j,s,e⟩ := h.progress i l
    rw [e]
    exact .next (ih (by omega)) s

theorem stream_total {X S : Path} {B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (ht : ∀ i < n, 0 < inc X i) (hs : ∀ i < n, S i ≤ S (i+1)) :
    ∃ D k, Stream X S B n D k := by
  have a (i : ℕ) : ∃ E j, i ≤ n → Run X S B i E j ∧ Ready X S B i E := by
    by_cases hi : i ≤ n
    · obtain ⟨E,j,f⟩ := run_total (X := X) (S := S) (n := i) hB
        (fun _ h => ht _ (lt_of_lt_of_le h hi)) (fun _ h => hs _ (lt_of_lt_of_le h hi))
      exact ⟨E,j,fun _ => f⟩
    exact ⟨openDeck (S 0),0,fun w => (hi w).elim⟩
  choose D k t using a
  have e := run_unique (t 0 (by omega)).1 (.start)
  refine ⟨D,k,e.1,e.2,?_⟩
  intro i hi
  obtain ⟨E,j,h,_⟩ := step_total (t i hi.le).2 hB (ht i hi) (hs i hi)
  have eq := run_unique (t (i+1) hi).1 (.next (t i hi.le).1 h)
  exact ⟨j,by rw [eq.1]; exact h,eq.2⟩

theorem stream_prefix {X S : Path} {B : ℝ} {n m D E k j}
    (h : Stream X S B n D k) (g : Stream X S B m E j) :
    ∀ i, i ≤ n → i ≤ m → D i = E i ∧ k i = j i :=
  fun i hn hm => run_unique (stream_run h i hn) (stream_run g i hm)

def ExactAnswers (r b q : Path) (B z : ℝ) (n : ℕ) (D : ℕ → Deck) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∃ η, Admissible r b B n η ∧
    state r q η z m = reading r q z m (D m) ∧
    ∀ δ, Admissible r b B n δ → reading r q z m (D m) ≤ state r q δ z m

theorem stream_exact (q : Path) (z : ℝ) {r b : Path} {B : ℝ} {n D k}
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B)
    (h : Stream (clockOf r) (total b) B n D k) : ExactAnswers r b q B z n D := by
  intro m hm hm'
  have rt : ∀ i < m, 0 < r i ∧ r i < 1 := fun i l => hr i (l.trans_le hm')
  obtain ⟨Y,hY,f⟩ := run_correct hB (width_pos rt)
    (fun i l => monotone_total hb i.le_succ (by omega)) (stream_run h m hm') hm
  have out : reading r q z m (D m) = endpoint r q z m Y := by
    rw [reading,← f]
    rfl
  rw [out]
  exact ⟨active Y r m,feasible hB rt hb hY,exact_value q z rt hY.forward,
    fun _ g => endpoint_le q z hm' rt hB hY g⟩

theorem stream_worst {r b q : Path} {B z : ℝ} {n D} (hn : 0 < n)
    (a : ExactAnswers r b q B z n D) :
    ∃ m ∈ Icc 1 n, ∃ η, Admissible r b B n η ∧
      state r q η z m = reading r q z m (D m) ∧
      ∀ j ∈ Icc 1 n, ∀ δ, Admissible r b B n δ →
        reading r q z m (D m) ≤ state r q δ z j := by
  have ne : (Icc 1 n).Nonempty := ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨m,hm,w⟩ := exists_min_image _ (fun i => reading r q z i (D i)) ne
  obtain ⟨η,h,e,_⟩ := a m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
  refine ⟨m,hm,η,h,e,?_⟩
  intro j hj δ g
  obtain ⟨_,_,_,l⟩ := a j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  exact (w j hj).trans (l δ g)

/-- Totality and sharp objective for every end of the deterministic real-deque scan.
Each prefix uses at most 2i live cells and 4i cell tests through step i. -/
theorem all_ends (r b q : Path) (B z : ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    ∃ D k, Stream (clockOf r) (total b) B n D k ∧ ExactAnswers r b q B z n D ∧
      ∀ i ≤ n, (D i).cells.length + k i = 2*i ∧ (D i).cells.length ≤ 2*i ∧
        k i ≤ 2*i ∧ k i+2*i ≤ 4*i := by
  obtain ⟨D,k,h⟩ := stream_total (X := clockOf r) (S := total b) (n := n) hB
    (width_pos hr) (fun i a => monotone_total hb i.le_succ a)
  exact ⟨D,k,h,stream_exact q z hr hb hB h,
    fun i hi => run_cost (stream_run h i hi)⟩
#print axioms stream_run
#print axioms stream_total
#print axioms stream_prefix
#print axioms stream_exact
#print axioms stream_worst
#print axioms all_ends
end
end Periodic.Corridor
