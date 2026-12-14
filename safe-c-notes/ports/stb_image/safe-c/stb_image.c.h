#include "../safec.h"
typedef unsigned char stbi_uc;
static void stbi__resample_row_v_2(stbi_uc *__indexable out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs) _Pre(0 < w);
static void stbi__resample_row_h_2(stbi_uc *__indexable out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs) _Pre(0 < w);
static void stbi__resample_row_hv_2(stbi_uc *__indexable out_row, const stbi_uc *__counted_by(w) near_row, const stbi_uc *__counted_by(w) far_row, int w, int hs) _Pre(0 < w);
static void stbi__resample_row_generic(stbi_uc *__indexable out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs) _Pre(0 < w);
