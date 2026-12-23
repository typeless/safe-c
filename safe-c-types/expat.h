/* expat's parser: made by XML_ParserCreate, freed by XML_ParserFree. Left
   out: the handler setters (XML_SetElementHandler, XML_SetUserData and the
   rest) because they store a callback and a void* that expat passes back
   later, which no annotation here can say; XML_GetBuffer/XML_ParseBuffer,
   which hand out a buffer inside the parser. A program that needs handlers
   declares them in an '__unsafe' function. */
#pragma once
#include_next <expat.h>
#pragma clang safe_c types

/* expat.h:997 "Frees memory used by the parser." Takes the parser itself, not
   its address, so the caller's variable is moved-from. */
void XML_ParserFree(XML_Parser _Owned parser);

/* expat.h:239 "encoding is the encoding specified by the external protocol or
   NULL if there is none specified." Returns NULL if memory runs out
   (xmlparse.c). */
XML_Parser _Owned _Nullable XML_ParserCreate(const XML_Char *_Nullable __null_terminated encoding)
    __attribute__((malloc(XML_ParserFree, 1)));

/* expat.h:290 resets the parser for another document; the parser stays the
   caller's. Same encoding rule as XML_ParserCreate. */
XML_Bool XML_ParserReset(XML_Parser parser,
                         const XML_Char *_Nullable __null_terminated encoding);

/* expat.h:791 "Parses some input." len bytes at s. expat copies what it needs
   of an unfinished token into its own buffer (xmlparse.c), so s is not kept.
   s is not declared nullable: a final call with no more data passes "" and
   len 0 ("len may be zero for this call", :783). */
enum XML_Status XML_Parse(XML_Parser parser,
                          const char *__counted_by(len) s, int len, int isFinal);

/* expat.h:930 numbers read from the parser, valid after XML_Parse returned
   XML_STATUS_ERROR (:926). */
enum XML_Error XML_GetErrorCode(XML_Parser parser);
XML_Size XML_GetCurrentLineNumber(XML_Parser parser);
XML_Size XML_GetCurrentColumnNumber(XML_Parser parser);
XML_Index XML_GetCurrentByteIndex(XML_Parser parser);


/* Left out: XML_ErrorString and XML_ExpatVersion return static strings, but
   their header declarations (a typedef'd 'const XML_LChar *') carry no
   terminator, and a types file cannot add '__null_terminated' to a result
   ("conflicting '__terminated_by'"), so a program could not print them. */
