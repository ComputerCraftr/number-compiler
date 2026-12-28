theory Double_Reverse_Seed196_Physical_Graph
  imports Double_Reverse_Seed196_Block_Binding.Double_Reverse_Seed196_Block_Binding
begin

text \<open>A closed finite graph becomes an invariant of the physical rows
once its initial state and its connection to the source port are proved.\<close>

lemma seed196_port_mod192:
  "seed196_physical_port (n mod 192) = seed196_physical_port n"
proof -
  have period: "seed196_physical_port (x+192) = seed196_physical_port x" for x
    using seed196_port_period96[of x] seed196_port_period96[of "x+96"]
    by (simp add: add.assoc)
  have multiples: "seed196_physical_port (r+192*q) = seed196_physical_port r" for r q
  proof (induction q)
    case 0 then show ?case by simp
  next
    case (Suc q)
    have plus: "r+192*Suc q = (r+192*q)+192" by (simp only: mult_Suc_right add.assoc)
    show ?case by (simp only: plus period Suc.IH)
  qed
  have split: "n = n mod 192 + 192*(n div 192)"
    using div_mult_mod_eq[of n 192] by arith
  show ?thesis using multiples[of "n mod 192" "n div 192"] split by metis
qed

lemma seed196_node_at_block:
  "seed196_152_node w k = (k mod 192, seed196_152_aperture w 0)"
  by (simp add: seed196_152_node_def seed196_152_aperture_def)

lemma seed196_physical_graph_successor:
  assumes closed: "aperture_graph_closed seed196_physical_port graph"
    and present: "seed196_152_node (seed196_152_row block) block \<in> graph"
  shows "seed196_152_node (seed196_152_row (Suc block)) (Suc block) \<in> graph"
proof -
  let ?ds = "seed196_152_aperture (seed196_152_row block) 0"
  let ?phase = "block mod 192"
  have state: "(?phase,?ds) \<in> graph" using present by (simp only: seed196_node_at_block)
  have step: "((?phase+1) mod 192,
      fst (aperture_four ?ds (seed196_physical_port ?phase) (seed196_exterior_bit block))) \<in> graph"
    by (rule aperture_graph_step(2)[OF closed state seed196_exterior_bit_bound])
  have phase: "(?phase+1) mod 192 = Suc block mod 192"
    by (subst mod_add_left_eq, simp)
  show ?thesis using step seed196_block_physical_action[of block]
    by (simp only: seed196_port_mod192 phase seed196_node_at_block fst_conv)
qed

lemma seed196_physical_graph_future:
  assumes closed: "aperture_graph_closed seed196_physical_port graph"
    and entry: "seed196_152_node (seed196_152_row start) start \<in> graph"
  shows "seed196_152_node (seed196_152_row (start+n)) (start+n) \<in> graph"
  using entry
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  then show ?case using seed196_physical_graph_successor[OF closed, of "start+n"] by simp
qed

ML \<open>
 val checked = @{thms seed196_port_mod192 seed196_physical_graph_successor seed196_physical_graph_future};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted physical graph induction";
\<close>
end
