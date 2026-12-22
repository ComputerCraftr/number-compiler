theory Double_Reverse_Seed196_Symbolic_Interface
  imports Double_Reverse_Seed196_Physical_Graph.Double_Reverse_Seed196_Physical_Graph
    Double_Reverse_Seed196_3016_Binding.Double_Reverse_Seed196_3016_Binding
begin

definition aperture_emission_signature :: "nat list \<Rightarrow> nat \<times> nat" where
  "aperture_emission_signature ds =
    (ds ! 0, threshold5_digit (aperture_carry (ds ! 1) (ds ! 0)))"

definition aperture_signature_word :: "nat \<times> nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat \<Rightarrow> nat list" where
  "aperture_signature_word signature port =
    (let (x,bit) = signature; (a,b,c,d) = port;
      h = aperture_carry x (5*a); y = (2*h+bit) mod 10
     in [x,h,y,aperture_carry y (5*c)])"

lemma aperture_head_word_signature:
  "aperture_head_word ds port =
    aperture_signature_word (aperture_emission_signature ds) port"
  by (cases port; simp add: aperture_head_word_def aperture_emission_signature_def
    aperture_signature_word_def Let_def aperture_carry_def double_reverse_first_pass_cell_def
    split: prod.splits)

lemma aperture_emission_signature_factor:
  assumes "1 < length ds"
  shows "snd (aperture_four ds port exterior) =
    aperture_signature_word (aperture_emission_signature ds) port"
  using aperture_head_word_correct[OF assms, of port exterior]
    aperture_head_word_signature[of ds port] by simp

text \<open>Equal current emission signatures are not by themselves a
successor congruence. This local pair is not claimed physically reachable.\<close>

lemma aperture_signature_not_successor_congruent:
  "aperture_port_admitted [5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (0,0,0,0)"
  "aperture_port_admitted [5,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (0,0,0,0)"
  "aperture_emission_signature [5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] =
    aperture_emission_signature [5,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]"
  "aperture_emission_signature (fst (aperture_four [5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (0,0,0,0) 0)) \<noteq>
    aperture_emission_signature (fst (aperture_four [5,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (0,0,0,0) 0))"
  by code_simp+

lemma seed196_3016_emission_signature:
  "aperture_emission_signature (seed196_152_aperture (seed196_152_row 0) 0) = (5,1)"
  by (simp add: seed196_3016_literal_aperture aperture_emission_signature_def
    aperture_carry_def double_reverse_first_pass_cell_def threshold5_digit_def)

text \<open>A source-linked interface for a future symbolic aperture invariant.
No phase table, occurrence list, or unproved closure is supplied here. To
obtain the periodic physical readout, a caller must prove all three premises:
entry, closure for both exterior bits, and a phase-indexed emitted word.\<close>

lemma seed196_symbolic_reachable:
  fixes invariant :: "nat \<Rightarrow> nat list \<Rightarrow> bool"
  assumes entry: "invariant 0 (seed196_152_aperture (seed196_152_row 0) 0)"
    and closed: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      invariant (Suc k) (fst (aperture_four ds (seed196_physical_port k) exterior))"
  shows "invariant k (seed196_152_aperture (seed196_152_row k) 0)"
proof (induction k)
  case 0
  show ?case by (rule entry)
next
  case (Suc k)
  have bit: "seed196_exterior_bit k < 2" by (rule seed196_exterior_bit_bound)
  have step: "invariant (Suc k)
    (fst (aperture_four (seed196_152_aperture (seed196_152_row k) 0)
      (seed196_physical_port k) (seed196_exterior_bit k)))"
    by (rule closed[OF Suc.IH bit])
  show ?case using step by (simp only: seed196_block_physical_action fst_conv)
qed

lemma seed196_symbolic_block_word:
  fixes invariant :: "nat \<Rightarrow> nat list \<Rightarrow> bool" and word :: "nat \<Rightarrow> nat list"
  assumes entry: "invariant 0 (seed196_152_aperture (seed196_152_row 0) 0)"
    and closed: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      invariant (Suc k) (fst (aperture_four ds (seed196_physical_port k) exterior))"
    and emits: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      snd (aperture_four ds (seed196_physical_port k) exterior) = word (k mod 192)"
  shows "[seed196_152_sample k 0, seed196_152_sample k 1,
      seed196_152_sample k 2, seed196_152_sample k 3] = word (k mod 192)"
proof -
  have member: "invariant k (seed196_152_aperture (seed196_152_row k) 0)"
    by (rule seed196_symbolic_reachable[OF entry closed])
  have bit: "seed196_exterior_bit k < 2" by (rule seed196_exterior_bit_bound)
  have block_word: "snd (aperture_four (seed196_152_aperture (seed196_152_row k) 0)
      (seed196_physical_port k) (seed196_exterior_bit k)) = word (k mod 192)"
    by (rule emits[OF member bit])
  show ?thesis using block_word by (simp only: seed196_block_physical_action snd_conv)
qed

lemma seed196_symbolic_period768:
  fixes invariant :: "nat \<Rightarrow> nat list \<Rightarrow> bool" and word :: "nat \<Rightarrow> nat list"
  assumes entry: "invariant 0 (seed196_152_aperture (seed196_152_row 0) 0)"
    and closed: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      invariant (Suc k) (fst (aperture_four ds (seed196_physical_port k) exterior))"
    and emits: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      snd (aperture_four ds (seed196_physical_port k) exterior) = word (k mod 192)"
    and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  let ?b = "(t-3016) div 4"
  let ?j = "(t-3016) mod 4"
  have small: "?j < 4" by simp
  have tick: "t = 3016+4*?b+?j" using div_mult_mod_eq[of "t-3016" 4] start by arith
  have shift: "(3016+4*b+j)+768 = 3016+4*(b+192)+j" for b j :: nat
    by (simp add: algebra_simps)
  have tick2: "t+768 = 3016+4*(?b+192)+?j"
    by (rule trans[OF arg_cong[where f="\<lambda>x::nat. x+768", OF tick] shift])
  have words: "[seed196_152_sample (?b+192) 0, seed196_152_sample (?b+192) 1,
      seed196_152_sample (?b+192) 2, seed196_152_sample (?b+192) 3] =
    [seed196_152_sample ?b 0, seed196_152_sample ?b 1,
      seed196_152_sample ?b 2, seed196_152_sample ?b 3]"
    using seed196_symbolic_block_word[OF entry closed emits, of "?b+192"]
      seed196_symbolic_block_word[OF entry closed emits, of ?b] by simp
  have sample: "seed196_152_sample (?b+192) ?j = seed196_152_sample ?b ?j"
  proof -
    have cases: "j=0 \<or> j=1 \<or> j=2 \<or> j=3" if "j < 4" for j :: nat
      using that by arith
    note eq = arg_cong[where f="\<lambda>xs::nat list. xs ! ?j", OF words]
    show ?thesis using eq cases[OF small] by auto
  qed
  show ?thesis using sample
    by (simp only: seed196_152_sample_physical tick2[symmetric] tick[symmetric])
qed

text \<open>The output premise can be factored through two head digits. The
physical left port is already periodic, and the exterior bit cannot affect
the emitted four-digit block. A phase-indexed head invariant would therefore
discharge output uniformity without listing full aperture occurrences. Its
existence, entry and closure are not asserted by this interface.\<close>

lemma seed196_head_factor_period768:
  fixes invariant :: "nat \<Rightarrow> nat list \<Rightarrow> bool" and heads :: "nat \<Rightarrow> nat list"
  assumes entry: "invariant 0 (seed196_152_aperture (seed196_152_row 0) 0)"
    and closed: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      invariant (Suc k) (fst (aperture_four ds (seed196_physical_port k) exterior))"
    and head: "\<And>k ds. invariant k ds \<Longrightarrow>
      1 < length ds \<and> take 2 ds = heads (k mod 192)"
    and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  let ?word = "\<lambda>p. aperture_head_word (heads p) (seed196_physical_port p)"
  have emits: "snd (aperture_four ds (seed196_physical_port k) exterior) = ?word (k mod 192)"
    if member: "invariant k ds" and bit: "exterior < 2" for k ds exterior
  proof -
    have size: "1 < length ds" and hs: "take 2 ds = heads (k mod 192)"
      using head[OF member] by auto
    have fact: "snd (aperture_four ds (seed196_physical_port k) exterior) =
      aperture_head_word (take 2 ds) (seed196_physical_port k)"
      using aperture_head_word_correct[OF size, of "seed196_physical_port k" exterior]
        aperture_head_word_take_two[OF size, of "seed196_physical_port k"] by simp
    show ?thesis using fact hs seed196_port_mod192[of k] by simp
  qed
  show ?thesis by (rule seed196_symbolic_period768[OF entry closed emits start])
qed

text \<open>Only the first digit and one threshold bit are needed for the
current output. Phase uniformity of this smaller observation is sufficient;
it is still a premise, not a proved invariant or successor quotient.\<close>

lemma seed196_signature_factor_period768:
  fixes invariant :: "nat \<Rightarrow> nat list \<Rightarrow> bool"
    and signatures :: "nat \<Rightarrow> nat \<times> nat"
  assumes entry: "invariant 0 (seed196_152_aperture (seed196_152_row 0) 0)"
    and closed: "\<And>k ds exterior. invariant k ds \<Longrightarrow> exterior < 2 \<Longrightarrow>
      invariant (Suc k) (fst (aperture_four ds (seed196_physical_port k) exterior))"
    and signature: "\<And>k ds. invariant k ds \<Longrightarrow> 1 < length ds \<and>
      aperture_emission_signature ds = signatures (k mod 192)"
    and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  let ?word = "\<lambda>p. aperture_signature_word (signatures p) (seed196_physical_port p)"
  have emits: "snd (aperture_four ds (seed196_physical_port k) exterior) = ?word (k mod 192)"
    if member: "invariant k ds" and bit: "exterior < 2" for k ds exterior
  proof -
    have size: "1 < length ds" and sig: "aperture_emission_signature ds = signatures (k mod 192)"
      using signature[OF member] by auto
    show ?thesis using aperture_emission_signature_factor[OF size,
      of "seed196_physical_port k" exterior] sig seed196_port_mod192[of k] by simp
  qed
  show ?thesis by (rule seed196_symbolic_period768[OF entry closed emits start])
qed

ML \<open>
 val checked = @{thms aperture_head_word_signature aperture_emission_signature_factor aperture_signature_not_successor_congruent seed196_3016_emission_signature seed196_symbolic_reachable seed196_symbolic_block_word seed196_symbolic_period768 seed196_head_factor_period768 seed196_signature_factor_period768};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted symbolic interface";
\<close>
end
