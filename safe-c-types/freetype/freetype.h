/* FreeType's library handle. Line numbers are FreeType 2.13's freetype.h.
   Reached from the FT_FREETYPE_H macro (ft2build.h), which expands to
   <freetype/freetype.h>, so this file sits at that path.
   Left out, and why: faces (FT_New_Face, FT_New_Memory_Face, FT_Done_Face,
   FT_Set_Pixel_Sizes, FT_Load_Char, ...). FT_Done_FreeType "Destroy a given
   FreeType library object and all of its children, including resources,
   drivers, faces, sizes, etc." (:2360), so a face is a borrow of its library,
   and a program that frees the library and then calls FT_Done_Face frees
   twice. A types file cannot say a handle is a child of another. Also
   FT_New_Memory_Face keeps its file_base pointer until FT_Done_Face (:2605
   "You must not deallocate the memory before calling FT_Done_Face"). */
#pragma once
#include_next <freetype/freetype.h>
#pragma clang safe_c types

/* :2351 "alibrary :: A handle to a new library object." Written on success,
   so *alibrary is an owner the call fills. */
FT_Error FT_Init_FreeType(FT_Library _Owned _Nullable *alibrary);

/* :2371 destroys the library with everything it owns, so the handle is spent. */
FT_Error FT_Done_FreeType(FT_Library _Owned library);

/* :5209 writes three ints; "library" is only read. */
void FT_Library_Version(FT_Library library, FT_Int *amajor, FT_Int *aminor,
                        FT_Int *apatch);
