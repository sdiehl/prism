/* Files and directories: the Unix boundary under the `Fs` capability. One call
 * performs one operation on its paths and answers a code, one line of why, and
 * the operation's bytes. The request and the response are the byte layouts
 * `Filesystem.pr` encodes and decodes. */
#ifndef PRISM_FS_H
#define PRISM_FS_H

#include "prism_internal.h"

long prism_prim_fs_call(long req);

#endif /* PRISM_FS_H */
