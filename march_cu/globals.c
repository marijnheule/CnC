/*
   MARCH Satisfiability Solver
   Copyright (C) 2001-2005 M.J.H. Heule, J.E. van Zwieten, and M. Dufour.
   Copyright (C) 2005-2017 M.J.H. Heule. [marijn@heule.nl]
*/

/* The global variables of march_cu, defined once.  They are declared (extern) in common.h, tree.h and
   distribution.h, where they used to be defined, which GCC 10 and later reject at link time. */

#include "common.h"
#include "tree.h"
#include "distribution.h"

/* common.h */
int *clause_red_depth;
char cubesFile[1024];
char initFile[1024];
unsigned int seed, hardLimit;
int *trail, trailSize;
int addIMP, addWFR, gah;
int *clause_reduction;
int *clause_SAT_flag;
int **big_to_binary, *btb_size, *big_global_table;
int conflicts;
int assigned_th;
double sum_th, factor_th;
double free_th;
int part_free;
int nr_cubes;
unsigned int cut_depth, cut_var, dynamic;
int mode, sharp_mode, quiet_mode;
char *cubeFile, *learnFile;
int cweight;
double downexp, fraction;
unsigned int cubeLimit;
unsigned int sl_iter, dl_iter;
float h_min, h_max, h_bin, h_dec;
float *hiRank, *clause_weight, *hiSum;
int kSAT_flag;
int dist_acc_flag;
int *literal_list, **clause_list, *clause_length, **clause_set, *clause_database, *big_occ;
int nrofbigclauses;
int target_rights, current_rights;
int *decisions;
int jump_depth;
int percent;
float *Rank;
int Rank_trigger;
float *diff, *_diff, *size_diff, *diff_tmp, *_diff_tmp, **diff_depth, *diff_table;
int initial_freevars;
double percentage_forced;
int *dpll_fixstackp, *end_fixstackp;
long long dl_possibility_counter, dl_actual_counter;
int *TernaryImpReduction;
int tree_elements;
float DL_trigger, DL_trigger_sum;
long long doublelook_count, doublelook_failed;
int bin_sat, bin_unsat;
int non_tautological_equivalences;
int **TernaryImp, *TernaryImpSize, *tmpTernaryImpSize;
int *lookaheadArray, lookaheadArrayLength;
int *bImp_satisfied;
int *bImp_start;
double *lengthWeight;
int *freevarsArray;
int nrofvars, nrofclauses, nrofceq, nroforigvars;
int original_nrofvars, original_nrofclauses;
int freevars, activevars, depth;
int **Ceq, **Veq, **VeqLUT, *CeqValues, *CeqSizes;
int *CeqStamps;
int *CeqDepends, *VeqDepends;
int *VeqLength;
int *eq_found;
tstamp current_node_stamp;
tstamp *timeAssignments, *node_stamps;
int **Cv, *Clength, **BinaryImp, *BinaryImpLength;
int *rstack, *rstackp, rstackSize;
int *look_fixstack, *look_fixstackp, look_fixstackSize;
int *look_resstack, *look_resstackp, look_resstackSize;
int *subsumestack,  *subsumestackp,  subsumestackSize;
int *bieqstack,  *bieqstackp,  bieqstackSize;
int *impstack,   *impstackp,   impstackSize;
int *forced_literal_array, forced_literals;
tstamp currentTimeStamp;
int iterCounter;
struct treeNode *treeArray;
int nodeCount;
long long lookAheadCount;
int unitResolveCount;
int necessary_assignments;
int lookDead, mainDead;

/* tree.h */
struct assignment *assignment_array;
int node_stamp, tree_stamp, changed;
int nrgiven;
int minpos;
int lastCTS;
int complement_value;
int impgiven;

/* distribution.h */
unsigned int current_record;
struct record *records;
