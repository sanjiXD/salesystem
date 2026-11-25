/*======================================================================
 *  文件名称：药房销售系统.c
 *  课题名称：程序设计题9 —— 药房销售系统
 *  主要功能：药品分类管理（增、删、改、查）、模拟销售、库存管理与预警、
 *            临期药品提醒、销售统计报表、数据文件持久化
 *  编译环境：Dev-C++ / gcc (C99) / MinGW-w64 / MSVC
 *     gcc 药房销售系统.c -o 药房销售系统.exe
 *  数据文件：drugs.txt（药品档案） sales.txt（销售流水） config.txt（参数）
 *            三个文件均保存在可执行文件所在目录
 *====================================================================*/
#define _CRT_SECURE_NO_WARNINGS

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <ctype.h>
#include <math.h>

#ifdef _WIN32
#include <windows.h>
#endif

/*=============================== 常量定义 ===========================*/
#define MAX_NAME    40      /* 药品名称最大字节数 */
#define MAX_CAT     24      /* 分类名称最大字节数 */
#define MAX_SPEC    28      /* 规格描述最大字节数 */
#define MAX_UNIT    12      /* 计量单位最大字节数 */
#define MAX_SHELF   12      /* 货位号最大字节数 */
#define MAX_DATE    11      /* 日期字符串长度 "YYYY-MM-DD" + '\0' */
#define MAX_DT      20      /* 日期时间字符串长度 "YYYY-MM-DD HH:MM" + '\0' */
#define MAX_LINE    512     /* 读文件时单行缓冲区大小 */
#define MAX_PATHBUF 600     /* 拼装文件全路径的缓冲区大小 */

#define FILE_DRUG   "drugs.txt"    /* 药品档案文件名 */
#define FILE_SALE   "sales.txt"    /* 销售流水文件名 */
#define FILE_CFG    "config.txt"   /* 系统参数文件名 */

#define NEAR_DAYS_DEFAULT 180      /* 临期预警默认天数（小于该天数视为临期） */

/* 控制台颜色（Windows 属性值） */
#define C_DEF     7         /* 默认：灰白 */
#define C_TITLE   14        /* 标题：黄色 */
#define C_MENU    11        /* 菜单：青色 */
#define C_OK      10        /* 成功/正常：绿色 */
#define C_WARN    13        /* 警告：粉紫 */
#define C_ERR     12        /* 错误：红色 */
#define C_HEAD    15        /* 表头：高亮白 */

/*=============================== 数据结构 ===========================*/

/* 药品档案结点：采用单链表存储，便于动态增删 */
typedef struct Drug {
    int    id;                  /* 药品编号（系统自动生成的流水号） */
    char   name[MAX_NAME];      /* 药品名称，如“阿莫西林胶囊” */
    char   category[MAX_CAT];   /* 功能分类，如“抗生素”“感冒用药” */
    char   spec[MAX_SPEC];      /* 规格，如“0.25g*24粒” */
    char   unit[MAX_UNIT];      /* 计量单位，如“盒”“瓶”“支” */
    double price;               /* 零售单价（元） */
    int    stock;               /* 当前库存量（单位同 unit） */
    int    sold;                /* 累计销售量（自上架以来的总销量） */
    int    lowLimit;            /* 库存下限，低于该值触发补货预警 */
    char   produceDate[MAX_DATE]; /* 生产日期，格式 YYYY-MM-DD */
    int    validMonths;         /* 有效期（月），用于推算失效日期 */
    char   shelf[MAX_SHELF];    /* 货位号，如“A-03-2” */
    struct Drug *next;          /* 指向下一个药品结点，尾结点为 NULL */
} Drug;

/* 销售流水结点：每完成一次模拟销售生成一条记录，用于统计报表 */
typedef struct SaleRecord {
    char   drugName[MAX_NAME];  /* 售出药品名称 */
    char   category[MAX_CAT];   /* 售出药品所属分类 */
    int    qty;                 /* 本次销售数量 */
    double amount;              /* 本次销售金额（元） */
    char   dateTime[MAX_DT];    /* 销售时间，格式 YYYY-MM-DD HH:MM */
    struct SaleRecord *next;    /* 指向下一条流水，尾结点为 NULL */
} SaleRecord;

/* 报表聚合用的临时结构：按分类或按药品汇总销售数据 */
typedef struct SumItem {
    char   key[MAX_NAME];       /* 汇总关键字（分类名或药品名） */
    int    qty;                 /* 合计销售数量 */
    double amount;              /* 合计销售金额（元） */
    int    times;               /* 销售笔数 */
} SumItem;

/* 临期报表用的临时结构：把药品指针与剩余天数组装在一起便于排序 */
typedef struct ExpiryPair {
    Drug *drug;                 /* 指向药品结点 */
    int   daysLeft;             /* 距失效日期的剩余天数，负数表示已过期 */
} ExpiryPair;

/*=============================== 全局变量 ===========================*/
static Drug       *g_drugHead = NULL;   /* 药品链表头指针 */
static SaleRecord *g_saleHead = NULL;   /* 销售流水链表头指针 */
static int         g_nearDays = NEAR_DAYS_DEFAULT; /* 临期预警天数阈值 */
static int         g_seqId    = 1;      /* 下一个可用的药品编号 */
static int         g_quit     = 0;      /* 输入流结束标志：1 表示应退出程序 */
static char        g_dataDir[MAX_PATHBUF] = ""; /* 数据文件所在目录（系统 ANSI 编码，供 fopen 使用） */
static char        g_dataDirShow[MAX_PATHBUF * 2] = ""; /* 数据目录的 UTF-8 形式，仅供屏幕显示 */

/*=============================== 函数声明 ===========================*/
/* ---- 控制台与显示 ---- */
static void consoleInit(void);
static void setColor(int color);
static void clearScreen(void);
static void hr(char ch, int n);
static int  dispWidth(const char *s);
static void putCell(const char *s, int width);
static void putCellRight(const char *s, int width);
static void putCenter(const char *s, int width);
static void printBanner(const char *title);
static void pauseScreen(void);
static void printMenuLine(const char *text);

/* ---- 输入 ---- */
static int  askInt(const char *prompt, int lo, int hi);
static void askString(const char *prompt, char *buf, int size);
static double askMoney(const char *prompt, double lo, double hi);
static int  askConfirm(const char *prompt);

/* ---- 日期 ---- */
static int  isLeapYear(int year);
static int  daysInMonth(int year, int month);
static int  parseDate(const char *text, int *y, int *m, int *d);
static void addMonths(const char *date, int months, char *out);
static int  daysUntil(const char *date);
static void todayString(char *buf, int size);
static void nowString(char *buf, int size);

/* ---- 文件 ---- */
static void initDataDir(void);
static void ansiToUtf8(const char *src, char *dst, int size);
static void utf8ToAnsi(const char *src, char *dst, int size);
static const char *categoryOfName(const char *name);
static void buildPath(char *out, int size, const char *fileName);
static void freeDrugs(void);
static void freeSales(void);
static int  loadDrugs(void);
static int  saveDrugs(void);
static int  loadSales(void);
static int  saveSales(void);
static void loadConfig(void);
static void saveConfig(void);
static void seedDemoData(void);

/* ---- 药品业务 ---- */
static Drug *findDrugById(int id);
static int   countDrugs(void);
static int   totalStock(void);
static void  showDrugHeader(void);
static void  showDrugRow(const Drug *d);
static void  showDrugDetail(const Drug *d);
static void  listAllDrugs(void);
static void  addDrug(void);
static void  queryDrug(void);
static void  modifyDrug(void);
static void  deleteDrug(void);
static void  nearExpiryReport(void);
static void  stockReport(void);
static void  sellDrug(void);
static void  sortBrowse(void);
static void  salesReport(void);
static void  dataMaintain(void);
static void  showMainMenu(void);
static int   cmpDrugBySold(const void *a, const void *b);
static int   cmpDrugByStockAsc(const void *a, const void *b);
static int   cmpDrugByStockDesc(const void *a, const void *b);
static int   cmpDrugByPriceDesc(const void *a, const void *b);
static int   cmpDrugById(const void *a, const void *b);
static int   cmpExpiryPair(const void *a, const void *b);
static int   cmpSumByQtyDesc(const void *a, const void *b);
static int   cmpSumByAmountDesc(const void *a, const void *b);
static int   cmpSumByKeyAsc(const void *a, const void *b);
static void  sortAndShow(int key, int topN);
static void  expiryOf(const Drug *d, char *out, int size);
static void  trimLine(char *s);
static void  copyStr(char *dst, int size, const char *src);
static int   matchName(const char *name, const char *key);

/*=============================== 控制台工具 =========================*/

/**
 * 函数名称：consoleInit
 * 功能描述：初始化控制台环境，把输入输出代码页设为 UTF-8，
 *           使中文字符与制表符能够正确显示，并设置窗口标题。
 * 参数说明：无
 * 返回值  ：无
 */
static void consoleInit(void)
{
#ifdef _WIN32
    SetConsoleOutputCP(65001);          /* 输出使用 UTF-8 代码页 */
    SetConsoleCP(65001);                /* 输入使用 UTF-8 代码页 */
    SetConsoleTitleA("药房销售管理系统"); /* 设置窗口标题 */
#endif
    setvbuf(stdout, NULL, _IONBF, 0);   /* 关闭输出缓冲，保证提示即时显示 */
}

/**
 * 函数名称：setColor
 * 功能描述：设置后续输出文字的颜色（仅 Windows 控制台有效）。
 * 参数说明：color —— 颜色属性值，见文件开头 C_* 宏
 * 返回值  ：无
 */
static void setColor(int color)
{
#ifdef _WIN32
    static HANDLE hOut = INVALID_HANDLE_VALUE;      /* 标准输出句柄缓存 */
    if (hOut == INVALID_HANDLE_VALUE) {
        hOut = GetStdHandle(STD_OUTPUT_HANDLE);
    }
    SetConsoleTextAttribute(hOut, (WORD)color);
#else
    (void)color;                                    /* 非 Windows 平台忽略颜色 */
#endif
}

/**
 * 函数名称：clearScreen
 * 功能描述：清屏，使每一屏菜单显示整洁。
 * 参数说明：无
 * 返回值  ：无
 */
static void clearScreen(void)
{
#ifdef _WIN32
    system("cls");
#else
    printf("\033[2J\033[H");
#endif
}

/**
 * 函数名称：hr
 * 功能描述：输出一条由指定字符组成的水平分隔线。
 * 参数说明：ch —— 组成分隔线的字符；n —— 字符个数
 * 返回值  ：无
 */
static void hr(char ch, int n)
{
    int i;                                  /* 循环计数器 */
    for (i = 0; i < n; i++) {
        putchar(ch);
    }
    putchar('\n');
}

/**
 * 函数名称：dispWidth
 * 功能描述：计算字符串在控制台中占用的显示列数。
 *           中文（UTF-8 多字节字符）占 2 列，ASCII 字符占 1 列，
 *           用于表格对齐。
 * 参数说明：s —— 待计算的字符串
 * 返回值  ：显示宽度（列数）
 */
static int dispWidth(const char *s)
{
    int width = 0;                          /* 累计显示宽度 */
    const unsigned char *p = (const unsigned char *)s; /* 按无符号字节遍历 */

    while (*p) {
        unsigned int cp = 0;                /* 当前字符的 Unicode 码点 */
        int bytes = 0;                      /* 当前字符占用的字节数 */

        if (*p < 0x80) {                    /* 单字节 ASCII 字符 */
            cp = *p;
            bytes = 1;
        } else if ((*p & 0xE0) == 0xC0) {   /* 2 字节 UTF-8 字符 */
            cp = *p & 0x1F;
            bytes = 2;
        } else if ((*p & 0xF0) == 0xE0) {   /* 3 字节 UTF-8 字符（常用汉字） */
            cp = *p & 0x0F;
            bytes = 3;
        } else if ((*p & 0xF8) == 0xF0) {   /* 4 字节 UTF-8 字符 */
            cp = *p & 0x07;
            bytes = 4;
        } else {                            /* 非法字节，按 1 列处理 */
            width += 1;
            p++;
            continue;
        }

        {   /* 拼接后续字节，得到完整码点 */
            int k;
            for (k = 1; k < bytes; k++) {
                if ((p[k] & 0xC0) != 0x80) {
                    break;
                }
                cp = (cp << 6) | (p[k] & 0x3F);
            }
        }

        /* 判断是否为“宽字符”（东亚全角字符），是则占 2 列 */
        if ((cp >= 0x1100 && cp <= 0x115F) || (cp >= 0x2E80 && cp <= 0xA4CF) ||
            (cp >= 0xAC00 && cp <= 0xD7A3) || (cp >= 0xF900 && cp <= 0xFAFF) ||
            (cp >= 0xFE30 && cp <= 0xFE6F) || (cp >= 0xFF00 && cp <= 0xFF60) ||
            (cp >= 0xFFE0 && cp <= 0xFFE6) || cp >= 0x20000) {
            width += 2;
        } else {
            width += 1;
        }
        p += bytes;
    }
    return width;
}

/**
 * 函数名称：putCell
 * 功能描述：按显示宽度左对齐输出单元格内容，不足部分用空格补齐。
 * 参数说明：s —— 单元格文本；width —— 单元格显示宽度
 * 返回值  ：无
 */
static void putCell(const char *s, int width)
{
    int w = dispWidth(s);                   /* 文本实际显示宽度 */
    printf("%s", s);
    while (w < width) {                     /* 补足空格保证列对齐 */
        putchar(' ');
        w++;
    }
    putchar(' ');
}

/**
 * 函数名称：putCellRight
 * 功能描述：按显示宽度右对齐输出单元格内容（用于数字列）。
 * 参数说明：s —— 单元格文本；width —— 单元格显示宽度
 * 返回值  ：无
 */
static void putCellRight(const char *s, int width)
{
    int w = dispWidth(s);                   /* 文本实际显示宽度 */
    while (w < width) {
        putchar(' ');
        w++;
    }
    printf("%s ", s);
}

/**
 * 函数名称：putCenter
 * 功能描述：按显示宽度居中输出单元格内容（用于表头）。
 * 参数说明：s —— 单元格文本；width —— 单元格显示宽度
 * 返回值  ：无
 */
static void putCenter(const char *s, int width)
{
    int w = dispWidth(s);                   /* 文本实际显示宽度 */
    int left = (width - w) / 2;             /* 左侧补空数 */
    int filled = 0;                         /* 已补空数 */
    while (filled < left) {
        putchar(' ');
        filled++;
    }
    printf("%s", s);
    filled += w;
    while (filled < width) {
        putchar(' ');
        filled++;
    }
    putchar(' ');
}

/**
 * 函数名称：printBanner
 * 功能描述：输出带边框的标题横幅，用于各功能界面顶部。
 * 参数说明：title —— 横幅标题文字
 * 返回值  ：无
 */
static void printBanner(const char *title)
{
    int inner = 74;                         /* 边框内部宽度 */
    int leftPad;                            /* 标题左侧留白 */
    int i;                                  /* 循环计数器 */

    setColor(C_TITLE);
    printf("\n+");
    hr('-', inner);
    printf("| ");
    leftPad = (inner - 1 - dispWidth(title)) / 2;
    for (i = 0; i < leftPad; i++) {
        putchar(' ');
    }
    printf("%s", title);
    for (i = 0; i < inner - 1 - leftPad - dispWidth(title); i++) {
        putchar(' ');
    }
    printf("|\n+");
    hr('-', inner);
    printf("|");
    setColor(C_DEF);
}

/**
 * 函数名称：printMenuLine
 * 功能描述：输出一行菜单项文字（青色），统一菜单风格。
 * 参数说明：text —— 菜单行内容
 * 返回值  ：无
 */
static void printMenuLine(const char *text)
{
    setColor(C_MENU);
    printf("  %s\n", text);
    setColor(C_DEF);
}

/**
 * 函数名称：pauseScreen
 * 功能描述：暂停程序，等待用户按回车键后继续。
 * 参数说明：无
 * 返回值  ：无
 */
static void pauseScreen(void)
{
    char line[16];                          /* 输入缓冲 */
    setColor(C_DEF);
    printf("\n  按回车键返回...");
    if (fgets(line, sizeof(line), stdin) == NULL) {
        g_quit = 1;                         /* 输入流已结束，标记退出 */
    }
}

/*=============================== 输入函数 ===========================*/

/**
 * 函数名称：askInt
 * 功能描述：读取一个指定范围内的整数，输入非法时提示并重新输入。
 * 参数说明：prompt —— 提示文字；lo —— 允许的最小值；hi —— 允许的最大值
 * 返回值  ：用户输入的合法整数；若输入流结束则返回 lo 并置 g_quit
 */
static int askInt(const char *prompt, int lo, int hi)
{
    char line[64];                          /* 行输入缓冲 */
    char *endp = NULL;                      /* strtol 解析结束位置 */
    long value = 0;                         /* 解析得到的数值 */

    for (;;) {
        setColor(C_MENU);
        printf("%s", prompt);
        setColor(C_DEF);
        if (fgets(line, sizeof(line), stdin) == NULL) {
            g_quit = 1;                     /* 输入结束 */
            return lo;
        }
        value = strtol(line, &endp, 10);
        if (endp == line) {                 /* 未读到任何数字 */
            setColor(C_ERR);
            printf("  输入无效，请输入 %d~%d 之间的整数！\n", lo, hi);
            setColor(C_DEF);
            continue;
        }
        while (*endp != '\0' && isspace((unsigned char)*endp)) {
            endp++;
        }
        if (*endp != '\0') {                /* 数字后面还有杂字符 */
            setColor(C_ERR);
            printf("  输入无效，请输入 %d~%d 之间的整数！\n", lo, hi);
            setColor(C_DEF);
            continue;
        }
        if (value < lo || value > hi) {     /* 超出范围 */
            setColor(C_ERR);
            printf("  超出范围，请输入 %d~%d 之间的整数！\n", lo, hi);
            setColor(C_DEF);
            continue;
        }
        return (int)value;
    }
}

/**
 * 函数名称：askString
 * 功能描述：读取一行字符串，去掉首尾空白；若为空则提示并重新输入。
 * 参数说明：prompt —— 提示文字；buf —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无（结果写入 buf）
 */
static void askString(const char *prompt, char *buf, int size)
{
    char line[MAX_LINE];                    /* 行输入缓冲 */
    int len;                                /* 字符串长度 */

    for (;;) {
        setColor(C_MENU);
        printf("%s", prompt);
        setColor(C_DEF);
        if (fgets(line, sizeof(line), stdin) == NULL) {
            g_quit = 1;
            buf[0] = '\0';
            return;
        }
        len = (int)strlen(line);
        while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r' ||
                           line[len - 1] == ' '  || line[len - 1] == '\t')) {
            line[--len] = '\0';             /* 去掉行尾空白与换行符 */
        }
        {
            char *start = line;             /* 首个非空白字符位置 */
            while (*start == ' ' || *start == '\t') {
                start++;
            }
            if (*start == '\0') {           /* 空输入 */
                setColor(C_ERR);
                printf("  输入不能为空，请重新输入！\n");
                setColor(C_DEF);
                continue;
            }
            if ((int)strlen(start) >= size) {
                setColor(C_ERR);
                printf("  内容过长（最多 %d 字节），请重新输入！\n", size - 1);
                setColor(C_DEF);
                continue;
            }
            strcpy(buf, start);
            return;
        }
    }
}

/**
 * 函数名称：askMoney
 * 功能描述：读取一个指定范围内的实数（金额），非法输入重新提示。
 * 参数说明：prompt —— 提示文字；lo —— 下限；hi —— 上限
 * 返回值  ：合法实数；输入流结束时返回 lo 并置 g_quit
 */
static double askMoney(const char *prompt, double lo, double hi)
{
    char line[64];                          /* 行输入缓冲 */
    char *endp = NULL;                      /* 解析结束位置 */
    double value = 0.0;                     /* 解析得到的数值 */

    for (;;) {
        setColor(C_MENU);
        printf("%s", prompt);
        setColor(C_DEF);
        if (fgets(line, sizeof(line), stdin) == NULL) {
            g_quit = 1;
            return lo;
        }
        value = strtod(line, &endp);
        if (endp == line) {                 /* 不是合法数字 */
            setColor(C_ERR);
            printf("  请输入有效数字！\n");
            setColor(C_DEF);
            continue;
        }
        while (*endp != '\0' && isspace((unsigned char)*endp)) {
            endp++;
        }
        if (*endp != '\0' || value < lo || value > hi) {
            setColor(C_ERR);
            printf("  数值无效，请输入 %.2f~%.2f 之间的数！\n", lo, hi);
            setColor(C_DEF);
            continue;
        }
        return value;
    }
}

/**
 * 函数名称：askConfirm
 * 功能描述：就某操作询问用户“确认/取消”。
 * 参数说明：prompt —— 提示文字
 * 返回值  ：1 表示确认；0 表示取消
 */
static int askConfirm(const char *prompt)
{
    char line[64];                          /* 行输入缓冲 */
    char *endp = NULL;                      /* 解析结束位置 */
    long value = 0;                         /* 解析得到的数值 */

    for (;;) {
        setColor(C_MENU);
        printf("%s(1=确认 0=取消) ", prompt);
        setColor(C_DEF);
        if (fgets(line, sizeof(line), stdin) == NULL) {
            g_quit = 1;                     /* 输入结束，视为取消 */
            return 0;
        }
        value = strtol(line, &endp, 10);
        if (endp == line) {
            setColor(C_ERR);
            printf("  请输入 1 表示确认，0 表示取消！\n");
            setColor(C_DEF);
            continue;
        }
        while (*endp != '\0' && isspace((unsigned char)*endp)) {
            endp++;
        }
        if (*endp != '\0' || value < 0 || value > 1) {
            setColor(C_ERR);
            printf("  请输入 1 表示确认，0 表示取消！\n");
            setColor(C_DEF);
            continue;
        }
        return (int)value;
    }
}

/*=============================== 日期工具 ===========================*/

/**
 * 函数名称：isLeapYear
 * 功能描述：判断给定年份是否为闰年。
 * 参数说明：year —— 四位年份
 * 返回值  ：1 表示闰年，0 表示平年
 */
static int isLeapYear(int year)
{
    return (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0);
}

/**
 * 函数名称：daysInMonth
 * 功能描述：求某年某月的天数，考虑闰年二月。
 * 参数说明：year —— 年份；month —— 月份（1~12）
 * 返回值  ：该月天数
 */
static int daysInMonth(int year, int month)
{
    static const int table[12] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
                                            /* 平年各月天数表 */
    if (month == 2 && isLeapYear(year)) {
        return 29;
    }
    if (month < 1 || month > 12) {
        return 30;
    }
    return table[month - 1];
}

/**
 * 函数名称：parseDate
 * 功能描述：把 "YYYY-MM-DD" 形式的字符串解析为年、月、日，并校验合法性。
 * 参数说明：text —— 日期字符串；y、m、d —— 输出参数，分别接收年、月、日
 * 返回值  ：1 表示解析成功且日期合法，0 表示失败
 */
static int parseDate(const char *text, int *y, int *m, int *d)
{
    int year = 0, month = 0, day = 0;       /* 临时存放年月日 */
    char tail = 0;                          /* 用于检查字符串是否恰好结束 */

    if (sscanf(text, "%4d-%2d-%2d%c", &year, &month, &day, &tail) != 3) {
        return 0;                           /* 格式不符 */
    }
    if (year < 1900 || year > 2100 || month < 1 || month > 12 ||
        day < 1 || day > daysInMonth(year, month)) {
        return 0;                           /* 日期越界 */
    }
    *y = year;
    *m = month;
    *d = day;
    return 1;
}

/**
 * 函数名称：addMonths
 * 功能描述：在给定日期上增加若干个月，得到失效日期（月末不足时取当月最后一天）。
 * 参数说明：date —— 起始日期 "YYYY-MM-DD"；months —— 增加的月数；
 *            out  —— 结果缓冲区，长度不小于 MAX_DATE
 * 返回值  ：无（结果写入 out）
 */
static void addMonths(const char *date, int months, char *out)
{
    int year = 0, month = 0, day = 0;       /* 起止日期的年、月、日 */
    int total;                              /* 换算后的总月数 */
    int lastDay;                            /* 目标月份的最后一天 */

    if (!parseDate(date, &year, &month, &day)) {
        strcpy(out, "0000-00-00");
        return;
    }
    total = year * 12 + (month - 1) + months;   /* 以“年*12+月”形式累加 */
    year = total / 12;
    month = total % 12 + 1;
    lastDay = daysInMonth(year, month);
    if (day > lastDay) {
        day = lastDay;
    }
    sprintf(out, "%04d-%02d-%02d", year, month, day);
}

/**
 * 函数名称：daysUntil
 * 功能描述：计算从今天到指定日期还有多少天（负值表示已经过期）。
 * 参数说明：date —— 目标日期 "YYYY-MM-DD"
 * 返回值  ：相差天数，日期非法时返回 0
 */
static int daysUntil(const char *date)
{
    int y = 0, m = 0, d = 0;                /* 目标日期 */
    struct tm tmExp = { 0 };                /* 目标日期的 tm 结构 */
    struct tm tmNow = { 0 };                /* 今天的 tm 结构 */
    time_t tExp;                            /* 目标日期的 time_t 值 */
    time_t tNow;                            /* 今天的 time_t 值 */
    double diffDays;                        /* 相差天数 */

    if (!parseDate(date, &y, &m, &d)) {
        return 0;
    }
    tmExp.tm_year = y - 1900;
    tmExp.tm_mon  = m - 1;
    tmExp.tm_mday = d;
    tmExp.tm_hour = 12;                     /* 取正午，避免夏令时误差 */
    tmExp.tm_isdst = -1;

    tNow = time(NULL);
    tmNow = *localtime(&tNow);
    tmNow.tm_hour = 12;
    tmNow.tm_min  = 0;
    tmNow.tm_sec  = 0;
    tmNow.tm_isdst = -1;

    tExp = mktime(&tmExp);
    tNow = mktime(&tmNow);
    if (tExp == (time_t)-1 || tNow == (time_t)-1) {
        return 0;
    }
    diffDays = difftime(tExp, tNow) / 86400.0;  /* 秒差换算为天 */
    return (int)floor(diffDays + 0.5);
}

/**
 * 函数名称：todayString
 * 功能描述：取系统当前日期，格式化为 "YYYY-MM-DD"。
 * 参数说明：buf —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void todayString(char *buf, int size)
{
    time_t now = time(NULL);                /* 当前时间 */
    struct tm *tmv = localtime(&now);       /* 分解为年月日 */
    snprintf(buf, size, "%04d-%02d-%02d",
             tmv->tm_year + 1900, tmv->tm_mon + 1, tmv->tm_mday);
}

/**
 * 函数名称：nowString
 * 功能描述：取系统当前时间，格式化为 "YYYY-MM-DD HH:MM"。
 * 参数说明：buf —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void nowString(char *buf, int size)
{
    time_t now = time(NULL);                /* 当前时间 */
    struct tm *tmv = localtime(&now);       /* 分解为年月日时分 */
    snprintf(buf, size, "%04d-%02d-%02d %02d:%02d",
             tmv->tm_year + 1900, tmv->tm_mon + 1, tmv->tm_mday,
             tmv->tm_hour, tmv->tm_min);
}

/*=============================== 文件操作 ===========================*/

/**
 * 函数名称：initDataDir
 * 功能描述：确定数据文件所在目录。Windows 下取可执行文件所在目录，
 *           保证无论从何处启动程序都能找到数据文件；
 *           其他平台取当前工作目录。
 * 参数说明：无
 * 返回值  ：无
 */
static void ansiToUtf8(const char *src, char *dst, int size)
{
#ifdef _WIN32
    wchar_t wbuf[MAX_PATHBUF * 2];          /* 宽字符中间缓冲 */

    if (MultiByteToWideChar(CP_ACP, 0, src, -1, wbuf, MAX_PATHBUF * 2) > 0 &&
        WideCharToMultiByte(CP_UTF8, 0, wbuf, -1, dst, size, NULL, NULL) > 0) {
        return;                             /* 转换成功 */
    }
#endif
    copyStr(dst, size, src);                /* 非 Windows 或转换失败时原样复制 */
}

static void utf8ToAnsi(const char *src, char *dst, int size)
{
#ifdef _WIN32
    wchar_t wbuf[MAX_PATHBUF * 2];          /* 宽字符中间缓冲 */

    if (MultiByteToWideChar(CP_UTF8, 0, src, -1, wbuf, MAX_PATHBUF * 2) > 0 &&
        WideCharToMultiByte(CP_ACP, 0, wbuf, -1, dst, size, NULL, NULL) > 0) {
        return;                             /* 转换成功 */
    }
#endif
    copyStr(dst, size, src);                /* 非 Windows 或转换失败时原样复制 */
}

static void initDataDir(void)
{
#ifdef _WIN32
    char exePath[MAX_PATHBUF];              /* 可执行文件全路径 */
    DWORD len = GetModuleFileNameA(NULL, exePath, (DWORD)sizeof(exePath));
    if (len > 0 && len < sizeof(exePath)) {
        char *pos = strrchr(exePath, '\\');  /* 最后一个反斜杠位置 */
        if (pos != NULL) {
            *pos = '\0';
            strncpy(g_dataDir, exePath, sizeof(g_dataDir) - 1);
            g_dataDir[sizeof(g_dataDir) - 1] = '\0';
            ansiToUtf8(g_dataDir, g_dataDirShow, sizeof(g_dataDirShow));
            return;
        }
    }
#endif
    strcpy(g_dataDir, ".");                 /* 兜底：使用当前目录 */
    strcpy(g_dataDirShow, ".");
}

/**
 * 函数名称：buildPath
 * 功能描述：把数据目录与文件名拼接成完整路径。
 * 参数说明：out —— 结果缓冲区；size —— 缓冲区大小；fileName —— 文件名
 * 返回值  ：无
 */
static void buildPath(char *out, int size, const char *fileName)
{
#ifdef _WIN32
    snprintf(out, size, "%s\\%s", g_dataDir, fileName);
#else
    snprintf(out, size, "%s/%s", g_dataDir, fileName);
#endif
}

/**
 * 函数名称：freeDrugs
 * 功能描述：释放药品链表全部结点。
 * 参数说明：无
 * 返回值  ：无
 */
static void freeDrugs(void)
{
    Drug *p = g_drugHead;                   /* 当前待释放结点 */
    while (p != NULL) {
        Drug *next = p->next;               /* 先保存后继指针 */
        free(p);
        p = next;
    }
    g_drugHead = NULL;
}

/**
 * 函数名称：freeSales
 * 功能描述：释放销售流水链表全部结点。
 * 参数说明：无
 * 返回值  ：无
 */
static void freeSales(void)
{
    SaleRecord *p = g_saleHead;             /* 当前待释放结点 */
    while (p != NULL) {
        SaleRecord *next = p->next;         /* 先保存后继指针 */
        free(p);
        p = next;
    }
    g_saleHead = NULL;
}

/**
 * 函数名称：loadDrugs
 * 功能描述：从 drugs.txt 读入全部药品记录，建立药品链表。
 *           文件为“竖线分隔”的文本格式，以 # 开头的行为注释。
 * 参数说明：无
 * 返回值  ：读入的记录条数；文件不存在返回 -1
 */
static int loadDrugs(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    char line[MAX_LINE];                    /* 单行缓冲 */
    FILE *fp = NULL;                        /* 文件指针 */
    Drug *tail = NULL;                      /* 链表尾指针，用于尾插法 */
    int count = 0;                          /* 已读入的记录数 */

    freeDrugs();
    buildPath(path, sizeof(path), FILE_DRUG);
    fp = fopen(path, "r");
    if (fp == NULL) {
        return -1;                          /* 首次运行，文件尚不存在 */
    }
    while (fgets(line, sizeof(line), fp) != NULL) {
        char *tok[12];                      /* 拆分后的 12 个字段 */
        int n = 0;                          /* 实际字段个数 */
        Drug *d = NULL;                     /* 新建结点 */
        char *p = NULL;                     /* strtok 游标 */

        trimLine(line);
        if (line[0] == '\0' || line[0] == '#') {
            continue;                       /* 跳过空行与注释行 */
        }
        p = strtok(line, "|");
        while (p != NULL && n < 12) {
            tok[n++] = p;
            p = strtok(NULL, "|");
        }
        if (n < 12) {
            continue;                       /* 字段不全的记录直接丢弃 */
        }
        d = (Drug *)calloc(1, sizeof(Drug));
        if (d == NULL) {
            break;                          /* 内存不足，停止读入 */
        }
        d->id = atoi(tok[0]);
        copyStr(d->name, sizeof(d->name), tok[1]);
        copyStr(d->category, sizeof(d->category), tok[2]);
        copyStr(d->spec, sizeof(d->spec), tok[3]);
        copyStr(d->unit, sizeof(d->unit), tok[4]);
        d->price = atof(tok[5]);
        d->stock = atoi(tok[6]);
        d->sold = atoi(tok[7]);
        d->lowLimit = atoi(tok[8]);
        copyStr(d->produceDate, sizeof(d->produceDate), tok[9]);
        d->validMonths = atoi(tok[10]);
        copyStr(d->shelf, sizeof(d->shelf), tok[11]);

        if (d->id >= g_seqId) {
            g_seqId = d->id + 1;            /* 维护编号计数器 */
        }
        if (g_drugHead == NULL) {
            g_drugHead = d;
        } else {
            tail->next = d;
        }
        tail = d;
        count++;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：saveDrugs
 * 功能描述：把药品链表全部写入 drugs.txt，先写文件头注释再写记录。
 * 参数说明：无
 * 返回值  ：成功写入的记录条数；文件无法打开返回 -1
 */
static int saveDrugs(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    int count = 0;                          /* 已写出的记录数 */

    buildPath(path, sizeof(path), FILE_DRUG);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return -1;
    }
    fprintf(fp, "# 药房销售管理系统 药品档案文件\n");
    fprintf(fp, "# 字段：编号|名称|分类|规格|单位|单价|库存|累计销量|库存下限|生产日期|有效期月数|货位\n");
    while (p != NULL) {
        fprintf(fp, "%d|%s|%s|%s|%s|%.2f|%d|%d|%d|%s|%d|%s\n",
                p->id, p->name, p->category, p->spec, p->unit, p->price,
                p->stock, p->sold, p->lowLimit, p->produceDate,
                p->validMonths, p->shelf);
        count++;
        p = p->next;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：loadSales
 * 功能描述：从 sales.txt 读入销售流水，按时间顺序建立链表（尾插法）。
 * 参数说明：无
 * 返回值  ：读入的记录条数；文件不存在返回 -1
 */
static int loadSales(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    char line[MAX_LINE];                    /* 单行缓冲 */
    FILE *fp = NULL;                        /* 文件指针 */
    SaleRecord *tail = NULL;                /* 链表尾指针 */
    int count = 0;                          /* 已读入的记录数 */

    freeSales();
    buildPath(path, sizeof(path), FILE_SALE);
    fp = fopen(path, "r");
    if (fp == NULL) {
        return -1;
    }
    while (fgets(line, sizeof(line), fp) != NULL) {
        char *tok[5];                       /* 拆分后的 5 个字段 */
        int n = 0;                          /* 实际字段个数 */
        SaleRecord *r = NULL;               /* 新建结点 */
        char *p = NULL;                     /* strtok 游标 */

        trimLine(line);
        if (line[0] == '\0' || line[0] == '#') {
            continue;
        }
        p = strtok(line, "|");
        while (p != NULL && n < 5) {
            tok[n++] = p;
            p = strtok(NULL, "|");
        }
        if (n < 5) {
            continue;
        }
        r = (SaleRecord *)calloc(1, sizeof(SaleRecord));
        if (r == NULL) {
            break;
        }
        copyStr(r->drugName, sizeof(r->drugName), tok[0]);
        copyStr(r->category, sizeof(r->category), tok[1]);
        r->qty = atoi(tok[2]);
        r->amount = atof(tok[3]);
        copyStr(r->dateTime, sizeof(r->dateTime), tok[4]);
        if (g_saleHead == NULL) {
            g_saleHead = r;
        } else {
            tail->next = r;
        }
        tail = r;
        count++;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：saveSales
 * 功能描述：把销售流水链表全部写入 sales.txt。
 * 参数说明：无
 * 返回值  ：成功写出的记录条数；文件无法打开返回 -1
 */
static int saveSales(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */
    SaleRecord *p = g_saleHead;             /* 遍历指针 */
    int count = 0;                          /* 已写出的记录数 */

    buildPath(path, sizeof(path), FILE_SALE);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return -1;
    }
    fprintf(fp, "# 药房销售管理系统 销售流水文件\n");
    fprintf(fp, "# 字段：药品名称|分类|数量|金额|销售时间\n");
    while (p != NULL) {
        fprintf(fp, "%s|%s|%d|%.2f|%s\n",
                p->drugName, p->category, p->qty, p->amount, p->dateTime);
        count++;
        p = p->next;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：loadConfig
 * 功能描述：读取 config.txt 中的系统参数（临期预警天数）。
 * 参数说明：无
 * 返回值  ：无
 */
static void loadConfig(void)
{
    char path[MAX_PATHBUF];                 /* 配置文件全路径 */
    char line[MAX_LINE];                    /* 单行缓冲 */
    FILE *fp = NULL;                        /* 文件指针 */

    buildPath(path, sizeof(path), FILE_CFG);
    fp = fopen(path, "r");
    if (fp == NULL) {
        return;                             /* 没有配置文件时使用默认值 */
    }
    while (fgets(line, sizeof(line), fp) != NULL) {
        int v = 0;                          /* 解析出的整数参数 */
        if (sscanf(line, "nearDays=%d", &v) == 1 && v >= 1 && v <= 3650) {
            g_nearDays = v;
        }
    }
    fclose(fp);
}

/**
 * 函数名称：saveConfig
 * 功能描述：把系统参数写入 config.txt。
 * 参数说明：无
 * 返回值  ：无
 */
static void saveConfig(void)
{
    char path[MAX_PATHBUF];                 /* 配置文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */

    buildPath(path, sizeof(path), FILE_CFG);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return;
    }
    fprintf(fp, "# 药房销售管理系统 参数文件\n");
    fprintf(fp, "nearDays=%d\n", g_nearDays);
    fclose(fp);
}

/**
 * 函数名称：seedDemoData
 * 功能描述：首次运行（无数据文件）时生成一批贴近真实药房的示例数据，
 *           并生成近半年的模拟销售流水，便于演示统计功能。
 * 参数说明：无
 * 返回值  ：无
 */
static void seedDemoData(void)
{
    /* 示例药品表：名称、分类、规格、单位、单价、库存、销量、下限、
       生产日期（相对今天的天数差，负值表示多少天前）、有效期月数、货位 */
    static const struct {
        const char *name;       /* 药品名称 */
        const char *cate;       /* 功能分类 */
        const char *spec;       /* 规格 */
        const char *unit;       /* 单位 */
        double price;           /* 单价 */
        int stock;              /* 库存量 */
        int sold;               /* 累计销量 */
        int low;                /* 库存下限 */
        int ageDays;            /* 距今天数（生产日期） */
        int months;             /* 有效期月数 */
        const char *shelf;      /* 货位 */
    } demo[] = {
        { "感冒灵颗粒",       "感冒用药", "10g*9袋",     "盒", 12.50,  86, 214, 20,  120, 24, "A-01-1" },
        { "连花清瘟胶囊",     "感冒用药", "0.35g*24粒",  "盒", 23.80,  52, 168, 15,  200, 30, "A-01-2" },
        { "板蓝根颗粒",       "感冒用药", "10g*20袋",    "盒", 16.50,  64,  97, 20,  300, 24, "A-01-3" },
        { "阿莫西林胶囊",     "抗生素",   "0.25g*24粒",  "盒", 15.60,  40, 132, 15,  150, 24, "B-02-1" },
        { "头孢克肟分散片",   "抗生素",   "0.1g*12片",   "盒", 32.00,  28,  76, 10,  170, 24, "B-02-2" },
        { "阿奇霉素分散片",   "抗生素",   "0.25g*6片",   "盒", 26.40,  18,  43,  8,  240, 24, "B-02-3" },
        { "奥美拉唑肠溶胶囊", "消化系统", "20mg*14粒",   "盒", 18.90,  66, 158, 15,  100, 36, "C-03-1" },
        { "蒙脱石散",         "消化系统", "3g*10袋",     "盒", 21.50,  35,  88, 12,  210, 36, "C-03-2" },
        { "健胃消食片",       "消化系统", "0.8g*32片",   "盒",  9.80,  92, 205, 25,  160, 24, "C-03-3" },
        { "阿托伐他汀钙片",   "心血管",   "20mg*7片",    "盒", 29.90,  24,  61, 10,  130, 24, "D-04-1" },
        { "苯磺酸氨氯地平片", "心血管",   "5mg*7片",     "盒", 16.80,  31,  74, 10,  190, 36, "D-04-2" },
        { "阿司匹林肠溶片",   "心血管",   "100mg*30片",  "盒", 13.20,  47, 119, 15,  260, 36, "D-04-3" },
        { "维生素C片",        "维生素",   "100mg*100片", "瓶",  8.50, 120, 310, 30,  330, 24, "E-05-1" },
        { "复合维生素B片",    "维生素",   "100片",       "瓶",  9.80,  74, 143, 20,  410, 24, "E-05-2" },
        { "维生素AD滴剂",     "维生素",   "30粒",        "盒", 15.00,  16,  35,  8,  520, 18, "E-05-3" },
        { "布洛芬缓释胶囊",   "止痛消炎", "0.3g*20粒",   "盒", 17.20,  58, 176, 15,  140, 24, "F-06-1" },
        { "对乙酰氨基酚片",   "止痛消炎", "0.5g*10片",   "盒",  6.80,  95, 232, 20,  280, 36, "F-06-2" },
        { "双氯芬酸钠凝胶",   "止痛消炎", "20g",         "支", 22.60,  12,  28,  6,  600, 24, "F-06-3" },
        { "复方甘草片",       "呼吸系统", "100片",       "瓶",  7.50,  43, 121, 15,  220, 36, "G-07-1" },
        { "盐酸氨溴索口服液", "呼吸系统", "100ml",       "瓶", 25.00,  26,  69, 10,  175, 24, "G-07-2" },
        { "布地奈德鼻喷雾剂", "呼吸系统", "64ug*120喷",  "支", 58.00,   9,  22,  5,  365, 24, "G-07-3" },
        { "小儿感冒颗粒",     "儿科用药", "12g*10袋",    "盒", 14.00,  38,  91, 12,  150, 24, "H-08-1" },
        { "小儿氨酚黄那敏",   "儿科用药", "6g*10袋",     "盒", 11.60,  22,  54, 10,  230, 24, "H-08-2" },
        { "炉甘石洗剂",       "皮肤外用", "100ml",       "瓶",  9.90,  54, 112, 15,  310, 36, "I-09-1" },
        { "云南白药气雾剂",   "皮肤外用", "85g",         "瓶", 38.00,  17,  48,  8,  260, 36, "I-09-2" },
        { "藿香正气水",       "中成药",   "10ml*10支",   "盒", 12.00,  61, 187, 20,  190, 24, "J-10-1" },
        { "六味地黄丸",       "中成药",   "360丸",       "瓶", 19.80,  29,  63, 10,  400, 36, "J-10-2" },
        { "复方丹参滴丸",     "中成药",   "27g",         "瓶", 27.50,  21,  57, 10,  340, 36, "J-10-3" }
    };
    const int total = (int)(sizeof(demo) / sizeof(demo[0])); /* 示例药品条数 */
    char today[MAX_DATE];                   /* 今天的日期字符串 */
    int nowY = 0, nowM = 0, nowD = 0;       /* 今天日期的年月日 */
    int i;                                  /* 循环计数器 */
    Drug *tail = NULL;                      /* 链表尾指针 */

    freeDrugs();
    g_seqId = 1;
    todayString(today, sizeof(today));
    parseDate(today, &nowY, &nowM, &nowD);

    for (i = 0; i < total; i++) {
        Drug *d = (Drug *)calloc(1, sizeof(Drug));  /* 新建药品结点 */
        time_t t;                           /* 生产日期对应的时间戳 */
        struct tm tmv;                      /* 生产日期的 tm 结构 */

        if (d == NULL) {
            break;
        }
        d->id = g_seqId++;
        copyStr(d->name, sizeof(d->name), demo[i].name);
        copyStr(d->category, sizeof(d->category), demo[i].cate);
        copyStr(d->spec, sizeof(d->spec), demo[i].spec);
        copyStr(d->unit, sizeof(d->unit), demo[i].unit);
        d->price = demo[i].price;
        d->stock = demo[i].stock;
        d->sold = demo[i].sold;
        d->lowLimit = demo[i].low;
        d->validMonths = demo[i].months;
        copyStr(d->shelf, sizeof(d->shelf), demo[i].shelf);

        memset(&tmv, 0, sizeof(tmv));
        tmv.tm_year = nowY - 1900;
        tmv.tm_mon  = nowM - 1;
        tmv.tm_mday = nowD;
        tmv.tm_hour = 12;
        tmv.tm_isdst = -1;
        t = mktime(&tmv);
        t -= (time_t)demo[i].ageDays * 86400;   /* 往前推 ageDays 天作为生产日期 */
        {
            struct tm *pd = localtime(&t);      /* 分解生产日期 */
            snprintf(d->produceDate, sizeof(d->produceDate), "%04d-%02d-%02d",
                     pd->tm_year + 1900, pd->tm_mon + 1, pd->tm_mday);
        }

        if (g_drugHead == NULL) {
            g_drugHead = d;
        } else {
            tail->next = d;
        }
        tail = d;
    }

    /* 生成近 6 个月的模拟销售流水，让统计报表有数据可看 */
    {
        int monthBack;                      /* 往前推的月数 */
        int rec;                            /* 每月的记录条数 */
        srand(20260101);                    /* 固定随机种子，保证示例数据可复现 */
        for (monthBack = 5; monthBack >= 0; monthBack--) {
            for (rec = 0; rec < 22; rec++) {
                int idx = rand() % total;   /* 随机挑选一种药品 */
                int qty = 1 + rand() % 6;   /* 本次购买数量 1~6 */
                SaleRecord *r = (SaleRecord *)calloc(1, sizeof(SaleRecord));
                struct tm stm;              /* 销售时间结构 */
                struct tm base;             /* 基准时间（今天） */
                time_t tBase;               /* 基准时间戳 */
                time_t tSale;               /* 销售时间戳 */

                if (r == NULL) {
                    break;
                }
                copyStr(r->drugName, sizeof(r->drugName), demo[idx].name);
                copyStr(r->category, sizeof(r->category), demo[idx].cate);
                r->qty = qty;
                r->amount = demo[idx].price * qty;

                tBase = time(NULL);
                base = *localtime(&tBase);
                stm = base;
                stm.tm_mon  = base.tm_mon - monthBack;
                stm.tm_mday = 1 + rand() % 27;
                stm.tm_hour = 8 + rand() % 12;
                stm.tm_min  = rand() % 60;
                stm.tm_isdst = -1;
                tSale = mktime(&stm);
                {
                    struct tm *st = localtime(&tSale);   /* 分解销售时间 */
                    snprintf(r->dateTime, sizeof(r->dateTime), "%04d-%02d-%02d %02d:%02d",
                             st->tm_year + 1900, st->tm_mon + 1, st->tm_mday,
                             st->tm_hour, st->tm_min);
                }

                if (g_saleHead == NULL) {
                    g_saleHead = r;
                } else {
                    SaleRecord *q = g_saleHead;          /* 遍历指针 */
                    while (q->next != NULL) {
                        q = q->next;
                    }
                    q->next = r;
                }
            }
        }
    }
}

/*=============================== 通用小工具 =========================*/

/**
 * 函数名称：trimLine
 * 功能描述：去掉字符串末尾的换行符、回车符与空白字符（就地修改）。
 * 参数说明：s —— 待处理的字符串
 * 返回值  ：无
 */
static void trimLine(char *s)
{
    int len = (int)strlen(s);               /* 当前长度 */
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r' ||
                       s[len - 1] == ' '  || s[len - 1] == '\t')) {
        s[--len] = '\0';
    }
}

/**
 * 函数名称：copyStr
 * 功能描述：带长度限制的字符串复制，保证目标缓冲区以 '\0' 结尾。
 * 参数说明：dst —— 目标缓冲区；size —— 缓冲区大小；src —— 源字符串
 * 返回值  ：无
 */
static void copyStr(char *dst, int size, const char *src)
{
    if (size <= 0) {
        return;
    }
    strncpy(dst, src, (size_t)(size - 1));
    dst[size - 1] = '\0';
}

/**
 * 函数名称：expiryOf
 * 功能描述：根据生产日期与有效期月数推算失效日期。
 * 参数说明：d —— 药品结点；out —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void expiryOf(const Drug *d, char *out, int size)
{
    char tmp[MAX_DATE];                     /* 失效日期临时缓冲 */
    addMonths(d->produceDate, d->validMonths, tmp);
    copyStr(out, size, tmp);
}

/*=============================== 药品基础操作 =======================*/

/**
 * 函数名称：findDrugById
 * 功能描述：按编号在药品链表中查找药品。
 * 参数说明：id —— 药品编号
 * 返回值  ：找到返回结点指针，否则返回 NULL
 */
static Drug *findDrugById(int id)
{
    Drug *p = g_drugHead;                   /* 遍历指针 */
    while (p != NULL) {
        if (p->id == id) {
            return p;
        }
        p = p->next;
    }
    return NULL;
}

/**
 * 函数名称：countDrugs
 * 功能描述：统计当前药品种类数。
 * 参数说明：无
 * 返回值  ：药品链表的结点个数
 */
static int countDrugs(void)
{
    int n = 0;                              /* 计数器 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    while (p != NULL) {
        n++;
        p = p->next;
    }
    return n;
}

/**
 * 函数名称：totalStock
 * 功能描述：统计所有药品的库存总量。
 * 参数说明：无
 * 返回值  ：库存合计
 */
static int totalStock(void)
{
    int sum = 0;                            /* 库存合计 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    while (p != NULL) {
        sum += p->stock;
        p = p->next;
    }
    return sum;
}

/**
 * 函数名称：showDrugHeader
 * 功能描述：输出药品列表的表头。
 * 参数说明：无
 * 返回值  ：无
 */
static void showDrugHeader(void)
{
    setColor(C_HEAD);
    printf("  ");
    putCenter("编号", 4);
    putCenter("药品名称", 18);
    putCenter("分类", 10);
    putCenter("规格/单位", 16);
    putCenter("单价", 7);
    putCenter("库存", 5);
    putCenter("已售", 5);
    putCenter("有效期至", 11);
    printf("\n");
    setColor(C_DEF);
    hr('-', 84);
}

/**
 * 函数名称：showDrugRow
 * 功能描述：按统一表格格式输出一条药品记录。
 * 参数说明：d —— 待输出的药品结点
 * 返回值  ：无
 */
static void showDrugRow(const Drug *d)
{
    char idBuf[16];                         /* 编号文本 */
    char specBuf[MAX_SPEC + MAX_UNIT + 4];  /* “规格/单位”组合文本 */
    char priceBuf[24];                      /* 单价文本 */
    char stockBuf[16];                      /* 库存文本 */
    char soldBuf[16];                       /* 销量文本 */
    char expBuf[MAX_DATE + 4];              /* 失效日期文本 */

    snprintf(idBuf, sizeof(idBuf), "%d", d->id);
    snprintf(specBuf, sizeof(specBuf), "%s/%s", d->spec, d->unit);
    snprintf(priceBuf, sizeof(priceBuf), "%.2f", d->price);
    snprintf(stockBuf, sizeof(stockBuf), "%d", d->stock);
    snprintf(soldBuf, sizeof(soldBuf), "%d", d->sold);
    expiryOf(d, expBuf, sizeof(expBuf));

    printf("  ");
    putCellRight(idBuf, 4);
    putCell(d->name, 18);
    putCell(d->category, 10);
    putCell(specBuf, 16);
    putCellRight(priceBuf, 7);
    if (d->stock <= d->lowLimit) {          /* 低库存用红色提示 */
        setColor(C_ERR);
    }
    putCellRight(stockBuf, 5);
    setColor(C_DEF);
    putCellRight(soldBuf, 5);
    putCell(expBuf, 11);
    printf("\n");
}

/**
 * 函数名称：showDrugDetail
 * 功能描述：以“字段：值”的形式输出一条药品的完整信息。
 * 参数说明：d —— 待输出的药品结点
 * 返回值  ：无
 */
static void showDrugDetail(const Drug *d)
{
    char expBuf[MAX_DATE + 4];              /* 失效日期 */
    int leftDays;                           /* 距失效日期的天数 */

    expiryOf(d, expBuf, sizeof(expBuf));
    leftDays = daysUntil(expBuf);

    setColor(C_HEAD);
    printf("  ------------------------------------------------------------\n");
    setColor(C_DEF);
    printf("    编号：%-6d        名称：%s\n", d->id, d->name);
    printf("    分类：%-14s 规格：%s/%s\n", d->category, d->spec, d->unit);
    printf("    单价：%-8.2f 元    货位：%s\n", d->price, d->shelf);
    printf("    库存：%-6d %s     库存下限：%d\n", d->stock, d->unit, d->lowLimit);
    printf("    累计销量：%d %s   销售额：%.2f 元\n",
           d->sold, d->unit, d->sold * d->price);
    printf("    生产日期：%s     有效期：%d 个月\n", d->produceDate, d->validMonths);
    printf("    失效日期：%s     ", expBuf);
    if (leftDays < 0) {
        setColor(C_ERR);
        printf("状态：已过期 %d 天\n", -leftDays);
    } else if (leftDays <= g_nearDays) {
        setColor(C_WARN);
        printf("状态：临期（还剩 %d 天）\n", leftDays);
    } else {
        setColor(C_OK);
        printf("状态：正常（还剩 %d 天）\n", leftDays);
    }
    setColor(C_DEF);
    setColor(C_HEAD);
    printf("  ------------------------------------------------------------\n");
    setColor(C_DEF);
}

/*=============================== 新增药品 ===========================*/

/**
 * 函数名称：addDrug
 * 功能描述：录入一种新药品，校验各字段合法性并插入链表尾部。
 * 参数说明：无
 * 返回值  ：无
 */
static void addDrug(void)
{
    Drug *d = NULL;                         /* 新药品结点 */
    Drug *tail = g_drugHead;                /* 链表尾指针 */
    char name[MAX_NAME];                    /* 输入：药品名称 */
    char category[MAX_CAT];                 /* 输入：功能分类 */
    char spec[MAX_SPEC];                    /* 输入：规格 */
    char unit[MAX_UNIT];                    /* 输入：单位 */
    char shelf[MAX_SHELF];                  /* 输入：货位号 */
    char dateIn[MAX_DATE];                  /* 输入：生产日期 */
    double price;                           /* 输入：单价 */
    int stock;                              /* 输入：初始库存 */
    int lowLimit;                           /* 输入：库存下限 */
    int months;                             /* 输入：有效期月数 */
    Drug *p = NULL;                         /* 查重遍历指针 */
    int dup = 0;                            /* 重复标志 */

    printBanner("新增药品条目");
    askString("  药品名称：", name, sizeof(name));
    if (g_quit) return;

    /* 打印已有分类（去重），方便用户沿用统一的分类名称 */
    if (g_drugHead != NULL) {
        int shown = 0;                      /* 已显示的分类个数 */
        printf("\n  已有分类：");
        for (p = g_drugHead; p != NULL && shown < 12; p = p->next) {
            Drug *q = g_drugHead;           /* 用于判重的遍历指针 */
            int dupCat = 0;                 /* 是否已经输出过 */
            while (q != p) {
                if (strcmp(q->category, p->category) == 0) {
                    dupCat = 1;
                    break;
                }
                q = q->next;
            }
            if (!dupCat) {
                printf("%s  ", p->category);
                shown++;
            }
        }
        printf("\n");
    }
    askString("  功能分类：", category, sizeof(category));
    if (g_quit) return;
    askString("  规格（如 0.25g*24粒）：", spec, sizeof(spec));
    if (g_quit) return;
    askString("  计量单位（盒/瓶/支）：", unit, sizeof(unit));
    if (g_quit) return;
    price = askMoney("  零售单价(元)：", 0.01, 99999.0);
    if (g_quit) return;
    stock = askInt("  初始库存量：", 0, 999999);
    if (g_quit) return;
    lowLimit = askInt("  库存下限(低于该值预警)：", 0, 999999);
    if (g_quit) return;

    for (;;) {                              /* 循环直到输入合法日期 */
        askString("  生产日期(YYYY-MM-DD)：", dateIn, sizeof(dateIn));
        if (g_quit) return;
        {
            int y = 0, m = 0, day = 0;      /* 解析出的年月日 */
            if (parseDate(dateIn, &y, &m, &day)) {
                break;
            }
        }
        setColor(C_ERR);
        printf("  日期格式或数值不正确，请重新输入！\n");
        setColor(C_DEF);
    }
    months = askInt("  有效期(月)：", 1, 120);
    if (g_quit) return;
    askString("  货位号（如 A-01-1）：", shelf, sizeof(shelf));
    if (g_quit) return;

    /* 名称 + 规格相同视为重复药品 */
    for (p = g_drugHead; p != NULL; p = p->next) {
        if (strcmp(p->name, name) == 0 && strcmp(p->spec, spec) == 0) {
            dup = 1;
            break;
        }
    }
    if (dup) {
        setColor(C_ERR);
        printf("  已存在同名同规格药品（编号 %d），未新增！\n", p->id);
        setColor(C_DEF);
        return;
    }

    d = (Drug *)calloc(1, sizeof(Drug));
    if (d == NULL) {
        setColor(C_ERR);
        printf("  内存分配失败，新增失败！\n");
        setColor(C_DEF);
        return;
    }
    d->id = g_seqId++;                      /* 分配新编号 */
    copyStr(d->name, sizeof(d->name), name);
    copyStr(d->category, sizeof(d->category), category);
    copyStr(d->spec, sizeof(d->spec), spec);
    copyStr(d->unit, sizeof(d->unit), unit);
    d->price = price;
    d->stock = stock;
    d->sold = 0;
    d->lowLimit = lowLimit;
    copyStr(d->produceDate, sizeof(d->produceDate), dateIn);
    d->validMonths = months;
    copyStr(d->shelf, sizeof(d->shelf), shelf);
    d->next = NULL;

    if (g_drugHead == NULL) {
        g_drugHead = d;
    } else {
        while (tail->next != NULL) {
            tail = tail->next;
        }
        tail->next = d;
    }

    setColor(C_OK);
    printf("  新增成功！药品编号为 %d，系统将自动保存数据。\n", d->id);
    setColor(C_DEF);
    saveDrugs();
}

/*=============================== 查询药品 ===========================*/

/**
 * 函数名称：matchName
 * 功能描述：判断药品名称是否包含关键字（支持中文子串模糊匹配）。
 * 参数说明：name —— 药品名称；key —— 用户输入的关键字
 * 返回值  ：1 表示匹配，0 表示不匹配
 */
static int matchName(const char *name, const char *key)
{
    return strstr(name, key) != NULL;
}

/**
 * 函数名称：queryByName
 * 功能描述：按名称关键字模糊查询并输出结果。
 * 参数说明：无
 * 返回值  ：无
 */
static void queryByName(void)
{
    char key[MAX_NAME];                     /* 查询关键字 */
    Drug *p = NULL;                         /* 遍历指针 */
    int found = 0;                          /* 命中的记录数 */

    askString("  请输入药品名称关键字：", key, sizeof(key));
    if (g_quit) return;
    setColor(C_HEAD);
    printf("\n  查询结果：\n");
    setColor(C_DEF);
    showDrugHeader();
    for (p = g_drugHead; p != NULL; p = p->next) {
        if (matchName(p->name, key)) {
            showDrugRow(p);
            found++;
        }
    }
    if (found == 0) {
        setColor(C_WARN);
        printf("  未找到名称包含“%s”的药品。\n", key);
        setColor(C_DEF);
    } else {
        printf("  共找到 %d 条记录。\n", found);
    }
}

/**
 * 函数名称：queryByCategory
 * 功能描述：按功能分类精确查询并输出结果，同时统计该分类的库存与销量。
 * 参数说明：无
 * 返回值  ：无
 */
static void queryByCategory(void)
{
    char key[MAX_CAT];                      /* 查询的分类名 */
    Drug *p = NULL;                         /* 遍历指针 */
    int found = 0;                          /* 命中记录数 */
    int stockSum = 0;                       /* 该分类库存合计 */
    int soldSum = 0;                        /* 该分类销量合计 */

    if (g_drugHead != NULL) {
        int shown = 0;                      /* 已显示的分类个数 */
        printf("  现有分类：");
        for (p = g_drugHead; p != NULL && shown < 12; p = p->next) {
            Drug *q = g_drugHead;           /* 用于判重的遍历指针 */
            int dupCat = 0;                 /* 是否已经输出过 */
            while (q != p) {
                if (strcmp(q->category, p->category) == 0) {
                    dupCat = 1;
                    break;
                }
                q = q->next;
            }
            if (!dupCat) {
                printf("%s  ", p->category);
                shown++;
            }
        }
        printf("\n");
    }
    askString("  请输入功能分类：", key, sizeof(key));
    if (g_quit) return;
    showDrugHeader();
    for (p = g_drugHead; p != NULL; p = p->next) {
        if (strcmp(p->category, key) == 0) {
            showDrugRow(p);
            stockSum += p->stock;
            soldSum += p->sold;
            found++;
        }
    }
    if (found == 0) {
        setColor(C_WARN);
        printf("  分类“%s”下没有药品记录。\n", key);
        setColor(C_DEF);
    } else {
        printf("  该分类共 %d 种药品，库存合计 %d，累计销量合计 %d。\n",
               found, stockSum, soldSum);
    }
}

/**
 * 函数名称：queryById
 * 功能描述：按编号查询单个药品并显示完整信息。
 * 参数说明：无
 * 返回值  ：无
 */
static void queryById(void)
{
    int id;                                 /* 待查询的编号 */
    Drug *d = NULL;                         /* 查询结果 */

    id = askInt("  请输入药品编号：", 1, 999999);
    if (g_quit) return;
    d = findDrugById(id);
    if (d == NULL) {
        setColor(C_WARN);
        printf("  编号为 %d 的药品不存在。\n", id);
        setColor(C_DEF);
        return;
    }
    showDrugDetail(d);
}

/**
 * 函数名称：listAllDrugs
 * 功能描述：以表格形式列出全部药品，并统计品种数、库存总量、库存金额。
 * 参数说明：无
 * 返回值  ：无
 */
static void listAllDrugs(void)
{
    Drug *p = NULL;                         /* 遍历指针 */
    int n = 0;                              /* 品种计数 */
    int stockSum = 0;                       /* 库存合计 */
    int soldSum = 0;                        /* 销量合计 */
    double valueSum = 0.0;                  /* 库存金额合计 */

    showDrugHeader();
    for (p = g_drugHead; p != NULL; p = p->next) {
        showDrugRow(p);
        stockSum += p->stock;
        soldSum += p->sold;
        valueSum += p->stock * p->price;
        n++;
    }
    hr('-', 84);
    printf("  共 %d 种药品；库存合计 %d；累计销量 %d；库存金额 %.2f 元。\n",
           n, stockSum, soldSum, valueSum);
}

/**
 * 函数名称：queryDrug
 * 功能描述：药品查询子菜单的循环控制。
 * 参数说明：无
 * 返回值  ：无
 */
static void queryDrug(void)
{
    int choice;                             /* 子菜单选择 */

    for (;;) {
        clearScreen();
        printBanner("药品查询");
        printMenuLine("1. 按药品名称查询（支持关键字模糊匹配）");
        printMenuLine("2. 按功能分类查询");
        printMenuLine("3. 按药品编号查询");
        printMenuLine("4. 浏览全部药品");
        printMenuLine("5. 按累计销量排行（前 10 名）");
        printMenuLine("0. 返回主菜单");
        printf("\n");
        choice = askInt("  请选择 [0-5]：", 0, 5);
        if (g_quit || choice == 0) {
            return;
        }
        printf("\n");
        switch (choice) {
        case 1:
            queryByName();
            break;
        case 2:
            queryByCategory();
            break;
        case 3:
            queryById();
            break;
        case 4:
            listAllDrugs();
            break;
        case 5: {
            int topN;                       /* 显示条数 */
            topN = askInt("  显示前几名：", 1, 50);
            if (!g_quit) {
                sortAndShow(1, topN);       /* 1 表示按销量降序 */
            }
            break;
        }
        default:
            break;
        }
        pauseScreen();
        if (g_quit) {
            return;
        }
    }
}

/*=============================== 修改与删除 =========================*/

/**
 * 函数名称：modifyDrug
 * 功能描述：按编号找到药品后，逐项修改其字段，修改完成后立即写回文件。
 * 参数说明：无
 * 返回值  ：无
 */
static void modifyDrug(void)
{
    int id;                                 /* 待修改药品编号 */
    Drug *d = NULL;                         /* 待修改药品结点 */
    int choice;                             /* 字段选择 */

    printBanner("修改药品条目");
    id = askInt("  请输入要修改的药品编号：", 1, 999999);
    if (g_quit) return;
    d = findDrugById(id);
    if (d == NULL) {
        setColor(C_WARN);
        printf("  编号为 %d 的药品不存在。\n", id);
        setColor(C_DEF);
        return;
    }
    showDrugDetail(d);

    for (;;) {
        char text[MAX_NAME];                /* 文本输入缓冲 */
        int num;                            /* 整数输入缓冲 */
        double money;                       /* 实数输入缓冲 */
        int y = 0, m = 0, day = 0;          /* 日期校验用年月日 */

        printf("\n  可修改项：1-名称 2-分类 3-规格 4-单位 5-单价 6-库存\n");
        printf("            7-库存下限 8-生产日期 9-有效期 10-货位 0-结束修改\n");
        choice = askInt("  请选择要修改的项 [0-10]：", 0, 10);
        if (g_quit || choice == 0) {
            break;
        }
        switch (choice) {
        case 1:
            askString("  新名称：", text, sizeof(text));
            if (!g_quit) copyStr(d->name, sizeof(d->name), text);
            break;
        case 2:
            askString("  新分类：", text, sizeof(text));
            if (!g_quit) copyStr(d->category, sizeof(d->category), text);
            break;
        case 3:
            askString("  新规格：", text, sizeof(text));
            if (!g_quit) copyStr(d->spec, sizeof(d->spec), text);
            break;
        case 4:
            askString("  新单位：", text, sizeof(text));
            if (!g_quit) copyStr(d->unit, sizeof(d->unit), text);
            break;
        case 5:
            money = askMoney("  新单价(元)：", 0.01, 99999.0);
            if (!g_quit) d->price = money;
            break;
        case 6:
            num = askInt("  新库存量：", 0, 999999);
            if (!g_quit) d->stock = num;
            break;
        case 7:
            num = askInt("  新库存下限：", 0, 999999);
            if (!g_quit) d->lowLimit = num;
            break;
        case 8:
            askString("  新生产日期(YYYY-MM-DD)：", text, sizeof(text));
            if (g_quit) break;
            if (parseDate(text, &y, &m, &day)) {
                copyStr(d->produceDate, sizeof(d->produceDate), text);
            } else {
                setColor(C_ERR);
                printf("  日期不合法，本次修改已忽略！\n");
                setColor(C_DEF);
            }
            break;
        case 9:
            num = askInt("  新有效期(月)：", 1, 120);
            if (!g_quit) d->validMonths = num;
            break;
        case 10:
            askString("  新货位号：", text, sizeof(text));
            if (!g_quit) copyStr(d->shelf, sizeof(d->shelf), text);
            break;
        default:
            break;
        }
        if (g_quit) {
            break;
        }
        setColor(C_OK);
        printf("  已更新，当前记录如下：\n");
        setColor(C_DEF);
        showDrugDetail(d);
    }
    saveDrugs();
    setColor(C_OK);
    printf("  修改已保存到数据文件。\n");
    setColor(C_DEF);
}

/**
 * 函数名称：deleteDrug
 * 功能描述：按编号删除药品记录，删除前二次确认，并从链表中摘除结点。
 * 参数说明：无
 * 返回值  ：无
 */
static void deleteDrug(void)
{
    int id;                                 /* 待删除药品编号 */
    Drug *d = NULL;                         /* 待删除结点 */
    Drug *prev = NULL;                      /* 待删除结点的前驱 */
    int ok;                                 /* 确认结果 */

    printBanner("删除药品条目");
    id = askInt("  请输入要删除的药品编号：", 1, 999999);
    if (g_quit) return;
    d = findDrugById(id);
    if (d == NULL) {
        setColor(C_WARN);
        printf("  编号为 %d 的药品不存在。\n", id);
        setColor(C_DEF);
        return;
    }
    showDrugDetail(d);
    ok = askConfirm("  确认删除该药品记录吗？");
    if (g_quit || ok != 1) {
        setColor(C_WARN);
        printf("  已取消删除。\n");
        setColor(C_DEF);
        return;
    }
    if (g_drugHead == d) {
        g_drugHead = d->next;
    } else {
        prev = g_drugHead;
        while (prev != NULL && prev->next != d) {
            prev = prev->next;
        }
        if (prev != NULL) {
            prev->next = d->next;
        }
    }
    free(d);
    saveDrugs();
    setColor(C_OK);
    printf("  编号 %d 的药品已删除，数据文件已更新。\n", id);
    setColor(C_DEF);
}

/*=============================== 临期与库存 =========================*/

/**
 * 函数名称：cmpExpiryPair
 * 功能描述：临期报表排序用的比较函数，按剩余天数升序排列（越紧急越靠前）。
 * 参数说明：a、b —— 指向 ExpiryPair 结构的指针
 * 返回值  ：负数表示 a 在前，正数表示 b 在前
 */
static int cmpExpiryPair(const void *a, const void *b)
{
    const ExpiryPair *pa = (const ExpiryPair *)a;   /* 左侧元素 */
    const ExpiryPair *pb = (const ExpiryPair *)b;   /* 右侧元素 */
    return pa->daysLeft - pb->daysLeft;
}

/**
 * 函数名称：nearExpiryReport
 * 功能描述：列出所有临期（剩余天数不超过阈值）与已过期药品，按紧急程度排序。
 * 参数说明：无
 * 返回值  ：无
 */
static void nearExpiryReport(void)
{
    ExpiryPair *arr = NULL;                 /* 临期药品数组 */
    int n = 0;                              /* 实际元素个数 */
    int cap = 0;                            /* 数组容量 */
    Drug *p = NULL;                         /* 遍历指针 */
    char expBuf[MAX_DATE + 4];              /* 失效日期缓冲 */
    int i;                                  /* 循环计数器 */

    printBanner("临期药品提醒");
    for (p = g_drugHead; p != NULL; p = p->next) {
        int left;                           /* 剩余天数 */
        expiryOf(p, expBuf, sizeof(expBuf));
        left = daysUntil(expBuf);
        if (left <= g_nearDays) {           /* 进入临期范围 */
            if (n >= cap) {
                int newCap = (cap == 0) ? 16 : cap * 2;     /* 扩容后的容量 */
                ExpiryPair *tmp = (ExpiryPair *)realloc(arr,
                                       (size_t)newCap * sizeof(ExpiryPair));
                if (tmp == NULL) {
                    break;
                }
                arr = tmp;
                cap = newCap;
            }
            arr[n].drug = p;
            arr[n].daysLeft = left;
            n++;
        }
    }

    printf("  临期判定标准：距失效日期不足 %d 天。\n\n", g_nearDays);
    if (n == 0) {
        setColor(C_OK);
        printf("  当前没有临期或过期药品，库存状态良好。\n");
        setColor(C_DEF);
        free(arr);
        return;
    }
    qsort(arr, (size_t)n, sizeof(ExpiryPair), cmpExpiryPair);

    setColor(C_HEAD);
    printf("  ");
    putCenter("编号", 4);
    putCenter("药品名称", 18);
    putCenter("分类", 10);
    putCenter("生产日期", 11);
    putCenter("失效日期", 11);
    putCenter("剩余天数", 9);
    putCenter("状态", 10);
    printf("\n");
    setColor(C_DEF);
    hr('-', 80);

    for (i = 0; i < n; i++) {
        char idBuf[16];                     /* 编号文本 */
        char daysBuf[16];                   /* 天数文本 */
        char expBuf2[MAX_DATE + 4];         /* 失效日期文本 */
        char *state;                        /* 状态文字 */

        expiryOf(arr[i].drug, expBuf2, sizeof(expBuf2));
        snprintf(idBuf, sizeof(idBuf), "%d", arr[i].drug->id);
        snprintf(daysBuf, sizeof(daysBuf), "%d", arr[i].daysLeft);
        state = (arr[i].daysLeft < 0) ? "已过期" : "临期待处理";
        if (arr[i].daysLeft < 0) {
            setColor(C_ERR);
        } else {
            setColor(C_WARN);
        }
        printf("  ");
        putCellRight(idBuf, 4);
        putCell(arr[i].drug->name, 18);
        putCell(arr[i].drug->category, 10);
        putCell(arr[i].drug->produceDate, 11);
        putCell(expBuf2, 11);
        putCellRight(daysBuf, 9);
        putCell(state, 10);
        printf("\n");
        setColor(C_DEF);
    }
    hr('-', 80);
    printf("  共 %d 种药品需要处理，建议及时下架、退换或促销。\n", n);
    free(arr);
}

/**
 * 函数名称：stockReport
 * 功能描述：列出库存低于下限的药品，计算建议补货量（补至下限的 3 倍）。
 * 参数说明：无
 * 返回值  ：无
 */
static void stockReport(void)
{
    Drug **arr = NULL;                      /* 低库存药品指针数组 */
    int n = 0;                              /* 实际元素个数 */
    int cap = 0;                            /* 数组容量 */
    Drug *p = NULL;                         /* 遍历指针 */
    int i, j;                               /* 循环计数器 */

    printBanner("库存预警与补货建议");
    for (p = g_drugHead; p != NULL; p = p->next) {
        if (p->stock <= p->lowLimit) {
            if (n >= cap) {
                int newCap = (cap == 0) ? 16 : cap * 2;     /* 扩容后的容量 */
                Drug **tmp = (Drug **)realloc(arr, (size_t)newCap * sizeof(Drug *));
                if (tmp == NULL) {
                    break;
                }
                arr = tmp;
                cap = newCap;
            }
            arr[n++] = p;
        }
    }
    if (n == 0) {
        setColor(C_OK);
        printf("  所有药品库存均高于下限，无需补货。\n");
        setColor(C_DEF);
        free(arr);
        return;
    }

    /* 按缺口（下限-库存）从大到小排序，缺口大的优先补货 */
    for (i = 1; i < n; i++) {
        Drug *key = arr[i];                 /* 待插入元素 */
        j = i - 1;
        while (j >= 0 && (arr[j]->lowLimit - arr[j]->stock) <
                         (key->lowLimit - key->stock)) {
            arr[j + 1] = arr[j];
            j--;
        }
        arr[j + 1] = key;
    }

    setColor(C_HEAD);
    printf("  ");
    putCenter("编号", 4);
    putCenter("药品名称", 18);
    putCenter("分类", 10);
    putCenter("当前库存", 9);
    putCenter("库存下限", 9);
    putCenter("缺口", 7);
    putCenter("建议进货", 9);
    printf("\n");
    setColor(C_DEF);
    hr('-', 78);
    for (i = 0; i < n; i++) {
        char idBuf[16];                     /* 编号文本 */
        char stockBuf[16];                  /* 库存文本 */
        char lowBuf[16];                    /* 下限文本 */
        char gapBuf[16];                    /* 缺口文本 */
        char planBuf[16];                   /* 建议进货量文本 */
        int gap = arr[i]->lowLimit - arr[i]->stock;         /* 缺口 */
        int plan = arr[i]->lowLimit * 3 - arr[i]->stock;    /* 补至 3 倍下限 */

        if (plan < 1) {
            plan = 1;
        }
        snprintf(idBuf, sizeof(idBuf), "%d", arr[i]->id);
        snprintf(stockBuf, sizeof(stockBuf), "%d", arr[i]->stock);
        snprintf(lowBuf, sizeof(lowBuf), "%d", arr[i]->lowLimit);
        snprintf(gapBuf, sizeof(gapBuf), "%d", gap);
        snprintf(planBuf, sizeof(planBuf), "%d", plan);
        setColor(C_WARN);
        printf("  ");
        putCellRight(idBuf, 4);
        putCell(arr[i]->name, 18);
        putCell(arr[i]->category, 10);
        putCellRight(stockBuf, 9);
        putCellRight(lowBuf, 9);
        putCellRight(gapBuf, 7);
        putCellRight(planBuf, 9);
        printf("\n");
        setColor(C_DEF);
    }
    hr('-', 78);
    printf("  共 %d 种药品库存不足，建议按上表数量补货。\n", n);
    free(arr);
}

/*=============================== 模拟销售 ===========================*/

/**
 * 函数名称：nextSaleNo
 * 功能描述：生成销售单号，格式 S + 年月日时分秒 + 两位流水号。
 * 参数说明：out —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void nextSaleNo(char *out, int size)
{
    static int seq = 0;                     /* 当日流水号 */
    time_t now = time(NULL);                /* 当前时间 */
    struct tm *tmv = localtime(&now);       /* 分解时间 */
    seq++;
    snprintf(out, size, "S%04d%02d%02d%02d%02d%02d-%02d",
             tmv->tm_year + 1900, tmv->tm_mon + 1, tmv->tm_mday,
             tmv->tm_hour, tmv->tm_min, tmv->tm_sec, seq % 100);
}

/**
 * 函数名称：boxLine
 * 功能描述：按显示宽度输出小票的一行内容，右侧补空格保证边框对齐
 *           （中文在控制台占两列，因此不能用 %-Ns 直接补齐）。
 * 参数说明：content —— 行内容；width —— 行内容区显示宽度
 * 返回值  ：无
 */
static void boxLine(const char *content, int width)
{
    int w = dispWidth(content);             /* 内容实际显示宽度 */
    int i;                                  /* 循环计数器 */

    printf("  | ");
    printf("%s", content);
    for (i = w; i < width; i++) {
        putchar(' ');
    }
    printf(" |\n");
}

/**
 * 函数名称：printReceipt
 * 功能描述：输出一次销售的小票，包含单号、时间、药品、数量、金额与结余库存。
 * 参数说明：d —— 售出的药品；qty —— 数量；amount —— 金额；no —— 单号
 * 返回值  ：无
 */
static void printReceipt(const Drug *d, int qty, double amount, const char *no)
{
    char timeBuf[MAX_DT];                   /* 销售时间 */
    char buf[MAX_LINE];                     /* 单行内容缓冲 */
    int width = 50;                         /* 小票内容区显示宽度 */
    int i;                                  /* 循环计数器 */

    nowString(timeBuf, sizeof(timeBuf));
    setColor(C_OK);
    printf("\n  +");
    for (i = 0; i < width + 2; i++) putchar('-');
    printf("+\n");
    setColor(C_TITLE);
    printf("  |");
    putCenter("药 房 销 售 小 票", width + 2);
    printf("|\n");
    setColor(C_OK);
    printf("  +");
    for (i = 0; i < width + 2; i++) putchar('-');
    printf("+\n");
    setColor(C_DEF);

    snprintf(buf, sizeof(buf), "单号：%s", no);
    boxLine(buf, width);
    snprintf(buf, sizeof(buf), "时间：%s", timeBuf);
    boxLine(buf, width);
    snprintf(buf, sizeof(buf), "药品：%s", d->name);
    boxLine(buf, width);
    snprintf(buf, sizeof(buf), "规格：%s", d->spec);
    boxLine(buf, width);
    snprintf(buf, sizeof(buf), "单价：%.2f 元/%s   数量：%d %s",
             d->price, d->unit, qty, d->unit);
    boxLine(buf, width);
    snprintf(buf, sizeof(buf), "应收：%.2f 元", amount);
    boxLine(buf, width);
    snprintf(buf, sizeof(buf), "结余库存：%d %s   累计销量：%d %s",
             d->stock, d->unit, d->sold, d->unit);
    boxLine(buf, width);
    boxLine("收银员：系统自动出票   谢谢惠顾，祝您健康！", width);

    setColor(C_OK);
    printf("  +");
    for (i = 0; i < width + 2; i++) putchar('-');
    printf("+\n");
    setColor(C_DEF);
}

/**
 * 函数名称：sellDrug
 * 功能描述：模拟一次销售：按名称找到药品，校验库存，扣减库存并累加销量，
 *           生成销售流水与小票；库存不足时给出提示并拒绝销售。
 * 参数说明：无
 * 返回值  ：无
 */
static void sellDrug(void)
{
    char key[MAX_NAME];                     /* 用户输入的药品名称（可模糊） */
    Drug *hit[64];                          /* 命中的药品指针集合 */
    int hitCount = 0;                       /* 命中个数 */
    Drug *p = NULL;                         /* 遍历指针 */
    Drug *target = NULL;                    /* 最终选定的药品 */
    int qty;                                /* 购买数量 */
    double amount;                          /* 应收金额 */
    SaleRecord *r = NULL;                   /* 新增销售流水 */
    SaleRecord *tail = NULL;                /* 流水链表尾指针 */
    char no[32];                            /* 销售单号 */
    int ok;                                 /* 确认结果 */

    printBanner("模拟销售（收银台）");
    askString("  请输入药品名称（可输入关键字）：", key, sizeof(key));
    if (g_quit) return;

    for (p = g_drugHead; p != NULL && hitCount < 64; p = p->next) {
        if (matchName(p->name, key)) {
            hit[hitCount++] = p;
        }
    }
    if (hitCount == 0) {
        setColor(C_ERR);
        printf("  没有找到名称包含“%s”的药品，请确认后重试。\n", key);
        setColor(C_DEF);
        return;
    }
    if (hitCount == 1) {
        target = hit[0];
    } else {
        int id;                             /* 用户选择的编号 */
        setColor(C_WARN);
        printf("  找到 %d 种匹配药品，请按编号选择：\n", hitCount);
        setColor(C_DEF);
        showDrugHeader();
        {
            int i;                          /* 循环计数器 */
            for (i = 0; i < hitCount; i++) {
                showDrugRow(hit[i]);
            }
        }
        id = askInt("  请输入药品编号：", 1, 999999);
        if (g_quit) return;
        target = findDrugById(id);
        if (target == NULL) {
            setColor(C_ERR);
            printf("  编号不存在，销售取消。\n");
            setColor(C_DEF);
            return;
        }
    }

    showDrugDetail(target);
    if (target->stock <= 0) {
        setColor(C_ERR);
        printf("  该药品库存为 0，无法销售，请先补货！\n");
        setColor(C_DEF);
        return;
    }
    {
        char prompt[96];                    /* 数量提示文字 */
        snprintf(prompt, sizeof(prompt), "  购买数量（1~%d）：", target->stock);
        qty = askInt(prompt, 1, target->stock);
    }
    if (g_quit) return;
    if (qty > target->stock) {              /* 双保险：再次校验库存 */
        setColor(C_ERR);
        printf("  库存不足！当前库存 %d %s，本次需求 %d %s。\n",
               target->stock, target->unit, qty, target->unit);
        setColor(C_DEF);
        return;
    }

    amount = target->price * qty;
    if (amount < 0.005) {
        amount = 0.0;
    }
    printf("  应收金额：%.2f 元\n", amount);
    ok = askConfirm("  确认收款并出库？");
    if (g_quit || ok != 1) {
        setColor(C_WARN);
        printf("  已取消本次销售。\n");
        setColor(C_DEF);
        return;
    }

    target->stock -= qty;                   /* 扣减库存 */
    target->sold  += qty;                   /* 累加销量 */

    r = (SaleRecord *)calloc(1, sizeof(SaleRecord));
    if (r != NULL) {
        copyStr(r->drugName, sizeof(r->drugName), target->name);
        copyStr(r->category, sizeof(r->category), target->category);
        r->qty = qty;
        r->amount = amount;
        nowString(r->dateTime, sizeof(r->dateTime));
        if (g_saleHead == NULL) {
            g_saleHead = r;
        } else {
            tail = g_saleHead;
            while (tail->next != NULL) {
                tail = tail->next;
            }
            tail->next = r;
        }
    }

    nextSaleNo(no, sizeof(no));
    printReceipt(target, qty, amount, no);
    saveDrugs();
    saveSales();
    setColor(C_OK);
    printf("  销售完成，库存已扣减并写入销售流水文件。\n");
    setColor(C_DEF);
}

/*=============================== 排序浏览 ===========================*/

/**
 * 函数名称：cmpDrugBySold
 * 功能描述：qsort 比较函数，按累计销量从大到小排序。
 * 参数说明：a、b —— 指向 Drug* 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpDrugBySold(const void *a, const void *b)
{
    const Drug *da = *(const Drug *const *)a;   /* 左侧药品 */
    const Drug *db = *(const Drug *const *)b;   /* 右侧药品 */
    return db->sold - da->sold;
}

/**
 * 函数名称：cmpDrugByStockAsc
 * 功能描述：qsort 比较函数，按库存从小到大排序。
 * 参数说明：a、b —— 指向 Drug* 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpDrugByStockAsc(const void *a, const void *b)
{
    const Drug *da = *(const Drug *const *)a;   /* 左侧药品 */
    const Drug *db = *(const Drug *const *)b;   /* 右侧药品 */
    return da->stock - db->stock;
}

/**
 * 函数名称：cmpDrugByStockDesc
 * 功能描述：qsort 比较函数，按库存从大到小排序。
 * 参数说明：a、b —— 指向 Drug* 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpDrugByStockDesc(const void *a, const void *b)
{
    const Drug *da = *(const Drug *const *)a;   /* 左侧药品 */
    const Drug *db = *(const Drug *const *)b;   /* 右侧药品 */
    return db->stock - da->stock;
}

/**
 * 函数名称：cmpDrugByPriceDesc
 * 功能描述：qsort 比较函数，按单价从高到低排序。
 * 参数说明：a、b —— 指向 Drug* 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpDrugByPriceDesc(const void *a, const void *b)
{
    const Drug *da = *(const Drug *const *)a;   /* 左侧药品 */
    const Drug *db = *(const Drug *const *)b;   /* 右侧药品 */
    if (da->price < db->price) return 1;
    if (da->price > db->price) return -1;
    return 0;
}

/**
 * 函数名称：cmpDrugById
 * 功能描述：qsort 比较函数，按编号从小到大排序。
 * 参数说明：a、b —— 指向 Drug* 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpDrugById(const void *a, const void *b)
{
    const Drug *da = *(const Drug *const *)a;   /* 左侧药品 */
    const Drug *db = *(const Drug *const *)b;   /* 右侧药品 */
    return da->id - db->id;
}

/**
 * 函数名称：sortAndShow
 * 功能描述：把链表结点装入指针数组，按指定规则排序后输出前 N 条记录。
 * 参数说明：key —— 排序规则：1 销量降序 2 库存升序 3 库存降序
 *                     4 单价降序 5 编号升序
 *            topN —— 最多显示的记录条数
 * 返回值  ：无
 */
static void sortAndShow(int key, int topN)
{
    int n = countDrugs();                   /* 药品总数 */
    Drug **arr = NULL;                      /* 指针数组 */
    Drug *p = NULL;                         /* 遍历指针 */
    int i = 0;                              /* 循环计数器 */
    const char *title = "";                 /* 排序方式说明 */

    if (n == 0) {
        setColor(C_WARN);
        printf("  暂无药品数据。\n");
        setColor(C_DEF);
        return;
    }
    arr = (Drug **)malloc((size_t)n * sizeof(Drug *));
    if (arr == NULL) {
        setColor(C_ERR);
        printf("  内存不足，无法排序。\n");
        setColor(C_DEF);
        return;
    }
    for (p = g_drugHead; p != NULL; p = p->next) {
        arr[i++] = p;
    }

    switch (key) {
    case 1:
        qsort(arr, (size_t)n, sizeof(Drug *), cmpDrugBySold);
        title = "按累计销量从高到低排序";
        break;
    case 2:
        qsort(arr, (size_t)n, sizeof(Drug *), cmpDrugByStockAsc);
        title = "按库存量从低到高排序";
        break;
    case 3:
        qsort(arr, (size_t)n, sizeof(Drug *), cmpDrugByStockDesc);
        title = "按库存量从高到低排序";
        break;
    case 4:
        qsort(arr, (size_t)n, sizeof(Drug *), cmpDrugByPriceDesc);
        title = "按单价从高到低排序";
        break;
    default:
        qsort(arr, (size_t)n, sizeof(Drug *), cmpDrugById);
        title = "按药品编号升序排列";
        break;
    }

    printf("  %s（最多显示 %d 条）：\n", title, topN);
    showDrugHeader();
    if (n < topN) {
        topN = n;
    }
    for (i = 0; i < topN; i++) {
        showDrugRow(arr[i]);
    }
    hr('-', 84);
    free(arr);
}

/**
 * 函数名称：sortBrowse
 * 功能描述：排序浏览子菜单的循环控制。
 * 参数说明：无
 * 返回值  ：无
 */
static void sortBrowse(void)
{
    int choice;                             /* 排序方式选择 */
    int topN;                               /* 显示条数 */

    for (;;) {
        clearScreen();
        printBanner("排序浏览");
        printMenuLine("1. 按累计销量从高到低");
        printMenuLine("2. 按库存量从低到高（便于发现缺货）");
        printMenuLine("3. 按库存量从高到低（便于安排货位）");
        printMenuLine("4. 按单价从高到低");
        printMenuLine("5. 按药品编号升序");
        printMenuLine("0. 返回主菜单");
        printf("\n");
        choice = askInt("  请选择 [0-5]：", 0, 5);
        if (g_quit || choice == 0) {
            return;
        }
        if (choice == 5) {
            topN = countDrugs();
            if (topN == 0) topN = 1;
        } else {
            topN = askInt("  显示前几名（0 表示全部）：", 0, 999);
            if (g_quit) return;
            if (topN == 0) {
                topN = countDrugs();
            }
        }
        printf("\n");
        sortAndShow(choice, topN);
        pauseScreen();
        if (g_quit) return;
    }
}

/*=============================== 销售统计报表 =======================*/

/**
 * 函数名称：fputCell
 * 功能描述：向指定输出流写一个左对齐单元格，按显示宽度（中文占 2 列）补齐空格。
 * 参数说明：out —— 输出流；s —— 待输出字符串；width —— 单元格显示宽度
 * 返回值  ：无
 */
static void fputCell(FILE *out, const char *s, int width)
{
    int w = dispWidth(s);                   /* 字符串实际显示宽度 */
    int i;                                  /* 循环计数器 */
    fprintf(out, "%s", s);
    for (i = w; i < width; i++) {
        fputc(' ', out);
    }
}

/**
 * 函数名称：fputCellRight
 * 功能描述：向指定输出流写一个右对齐单元格，左侧补空格至指定显示宽度。
 * 参数说明：out —— 输出流；s —— 待输出字符串；width —— 单元格显示宽度
 * 返回值  ：无
 */
static void fputCellRight(FILE *out, const char *s, int width)
{
    int w = dispWidth(s);                   /* 字符串实际显示宽度 */
    int i;                                  /* 循环计数器 */
    for (i = w; i < width; i++) {
        fputc(' ', out);
    }
    fprintf(out, "%s", s);
}

/**
 * 函数名称：aggSales
 * 功能描述：把销售流水按指定维度聚合成 SumItem 数组，供各报表复用。
 * 参数说明：mode   —— 聚合维度：1 按分类，2 按药品名称，3 按月份
 *            outArr —— 输出参数，返回 malloc 得到的数组首地址（调用者负责 free）
 * 返回值  ：聚合得到的元素个数，0 表示无数据
 */
static int aggSales(int mode, SumItem **outArr)
{
    SumItem *arr = NULL;                    /* 聚合结果数组 */
    int n = 0;                              /* 元素个数 */
    int cap = 0;                            /* 数组容量 */
    SaleRecord *r = NULL;                   /* 流水遍历指针 */

    for (r = g_saleHead; r != NULL; r = r->next) {
        char key[MAX_NAME];                 /* 本条流水对应的聚合关键字 */
        int idx = -1;                       /* 已存在元素的下标，-1 表示未找到 */
        int i;                              /* 循环计数器 */

        if (mode == 3) {                    /* 按月份：取 "YYYY-MM" 共 7 个字符 */
            strncpy(key, r->dateTime, 7);
            key[7] = '\0';
        } else if (mode == 2) {             /* 按药品名称 */
            copyStr(key, sizeof(key), r->drugName);
        } else {                            /* 按功能分类 */
            copyStr(key, sizeof(key), r->category);
        }

        for (i = 0; i < n; i++) {
            if (strcmp(arr[i].key, key) == 0) {
                idx = i;
                break;
            }
        }
        if (idx < 0) {                      /* 出现新的关键字，追加一个元素 */
            if (n >= cap) {
                int newCap = (cap == 0) ? 16 : cap * 2;     /* 扩容后的容量 */
                SumItem *tmp = (SumItem *)realloc(arr,
                                        (size_t)newCap * sizeof(SumItem));
                if (tmp == NULL) {
                    *outArr = arr;
                    return n;
                }
                arr = tmp;
                cap = newCap;
            }
            idx = n++;
            memset(&arr[idx], 0, sizeof(SumItem));
            copyStr(arr[idx].key, sizeof(arr[idx].key), key);
        }
        arr[idx].qty    += r->qty;          /* 累加数量 */
        arr[idx].amount += r->amount;       /* 累加金额 */
        arr[idx].times  += 1;               /* 累加笔数 */
    }
    *outArr = arr;
    return n;
}

/**
 * 函数名称：cmpSumByQtyDesc
 * 功能描述：qsort 比较函数，按合计销量从大到小排序。
 * 参数说明：a、b —— 指向 SumItem 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpSumByQtyDesc(const void *a, const void *b)
{
    const SumItem *pa = (const SumItem *)a; /* 左侧元素 */
    const SumItem *pb = (const SumItem *)b; /* 右侧元素 */
    return pb->qty - pa->qty;
}

/**
 * 函数名称：cmpSumByAmountDesc
 * 功能描述：qsort 比较函数，按合计金额从大到小排序。
 * 参数说明：a、b —— 指向 SumItem 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpSumByAmountDesc(const void *a, const void *b)
{
    const SumItem *pa = (const SumItem *)a; /* 左侧元素 */
    const SumItem *pb = (const SumItem *)b; /* 右侧元素 */
    if (pa->amount < pb->amount) return 1;
    if (pa->amount > pb->amount) return -1;
    return 0;
}

/**
 * 函数名称：cmpSumByKeyAsc
 * 功能描述：qsort 比较函数，按关键字（月份字符串）升序排序。
 * 参数说明：a、b —— 指向 SumItem 的指针
 * 返回值  ：strcmp 的结果
 */
static int cmpSumByKeyAsc(const void *a, const void *b)
{
    const SumItem *pa = (const SumItem *)a; /* 左侧元素 */
    const SumItem *pb = (const SumItem *)b; /* 右侧元素 */
    return strcmp(pa->key, pb->key);
}

/**
 * 函数名称：reportSummary
 * 功能描述：输出销售总览：总笔数、总销量、总金额、客单价、动销品种数、
 *           最畅销药品，以及当前库存、缺货、临期等经营指标。
 * 参数说明：out —— 输出流（屏幕用 stdout，导出用文件指针）
 * 返回值  ：无
 */
static void reportSummary(FILE *out)
{
    SaleRecord *r = NULL;                   /* 流水遍历指针 */
    int times = 0;                          /* 销售笔数 */
    int qty = 0;                            /* 合计销售数量 */
    double amount = 0.0;                    /* 合计销售金额 */
    SumItem *arr = NULL;                    /* 药品维度聚合数组 */
    int n = 0;                              /* 动销品种数 */
    int i;                                  /* 循环计数器 */
    Drug *p = NULL;                         /* 药品遍历指针 */
    int lowCnt = 0;                         /* 库存不足品种数 */
    int expCnt = 0;                         /* 临期品种数 */

    for (r = g_saleHead; r != NULL; r = r->next) {
        times++;
        qty += r->qty;
        amount += r->amount;
    }
    n = aggSales(2, &arr);

    for (p = g_drugHead; p != NULL; p = p->next) {
        if (p->stock <= p->lowLimit) lowCnt++;
        {
            char expBuf[MAX_DATE + 4];      /* 失效日期缓冲 */
            expiryOf(p, expBuf, sizeof(expBuf));
            if (daysUntil(expBuf) <= g_nearDays) expCnt++;
        }
    }

    fprintf(out, "\n  【一、销售总览】\n");
    fprintf(out, "  ------------------------------------------------------------\n");
    fprintf(out, "   销售笔数        : %d 笔\n", times);
    fprintf(out, "   合计销售数量    : %d 件\n", qty);
    fprintf(out, "   合计销售金额    : %.2f 元\n", amount);
    fprintf(out, "   平均客单价      : %.2f 元/笔\n",
            (times > 0) ? amount / times : 0.0);
    fprintf(out, "   平均每笔件数    : %.2f 件/笔\n",
            (times > 0) ? (double)qty / times : 0.0);
    fprintf(out, "   动销品种数      : %d 种（当前在库 %d 种%s）\n",
            n, countDrugs(),
            (n > countDrugs()) ? "，含已下架品种" : "");
    fprintf(out, "   当前库存总量    : %d 件\n", totalStock());
    fprintf(out, "   库存不足品种    : %d 种\n", lowCnt);
    fprintf(out, "   临期/过期品种   : %d 种\n", expCnt);
    if (n > 0) {
        qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByQtyDesc);
        fprintf(out, "   最畅销药品      : %s（%d 件，%.2f 元）\n",
                arr[0].key, arr[0].qty, arr[0].amount);
        fprintf(out, "   销量前三名      : ");
        for (i = 0; i < n && i < 3; i++) {
            fprintf(out, "%s%s", (i > 0) ? "、" : "", arr[i].key);
        }
        fprintf(out, "\n");
    }
    fprintf(out, "  ------------------------------------------------------------\n");
    free(arr);
}

/**
 * 函数名称：reportCategory
 * 功能描述：按功能分类汇总销售情况，给出各类的销售额、销量、笔数与金额占比，
 *           便于分析哪一类药品最赚钱。
 * 参数说明：out —— 输出流
 * 返回值  ：无
 */
static void reportCategory(FILE *out)
{
    SumItem *arr = NULL;                    /* 分类聚合数组 */
    int n = 0;                              /* 分类个数 */
    int i;                                  /* 循环计数器 */
    Drug *p = NULL;                         /* 药品遍历指针 */
    double total = 0.0;                     /* 全部销售额，用于计算占比 */

    n = aggSales(1, &arr);
    if (n == 0) {
        fprintf(out, "\n  【二、分类销售统计】暂无销售流水。\n");
        free(arr);
        return;
    }
    for (i = 0; i < n; i++) {
        total += arr[i].amount;
    }
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByAmountDesc);

    fprintf(out, "\n  【二、分类销售统计】\n  ");
    fputCell(out, "功能分类", 14);
    fputCellRight(out, "品种数", 8);
    fputCellRight(out, "销售笔数", 10);
    fputCellRight(out, "销售数量", 10);
    fputCellRight(out, "销售金额(元)", 14);
    fputCellRight(out, "金额占比", 10);
    fprintf(out, "\n  ");
    for (i = 0; i < 66; i++) fputc('-', out);
    fprintf(out, "\n");

    for (i = 0; i < n; i++) {
        int kinds = 0;                      /* 该分类下的药品品种数 */
        char kindsBuf[16];                  /* 品种数文本 */
        char timesBuf[16];                  /* 笔数文本 */
        char qtyBuf[16];                    /* 数量文本 */
        char amtBuf[24];                    /* 金额文本 */
        char pctBuf[16];                    /* 占比文本 */

        for (p = g_drugHead; p != NULL; p = p->next) {
            if (strcmp(p->category, arr[i].key) == 0) kinds++;
        }
        snprintf(kindsBuf, sizeof(kindsBuf), "%d", kinds);
        snprintf(timesBuf, sizeof(timesBuf), "%d", arr[i].times);
        snprintf(qtyBuf, sizeof(qtyBuf), "%d", arr[i].qty);
        snprintf(amtBuf, sizeof(amtBuf), "%.2f", arr[i].amount);
        snprintf(pctBuf, sizeof(pctBuf), "%.1f%%",
                 (total > 0.0) ? 100.0 * arr[i].amount / total : 0.0);

        fprintf(out, "  ");
        fputCell(out, arr[i].key, 14);
        fputCellRight(out, kindsBuf, 8);
        fputCellRight(out, timesBuf, 10);
        fputCellRight(out, qtyBuf, 10);
        fputCellRight(out, amtBuf, 14);
        fputCellRight(out, pctBuf, 10);
        fprintf(out, "\n");
    }
    fprintf(out, "  ");
    for (i = 0; i < 66; i++) fputc('-', out);
    fprintf(out, "\n   合计销售金额：%.2f 元\n", total);
    free(arr);
}

/**
 * 函数名称：categoryOfName
 * 功能描述：按药品名称查找其功能分类：先查药品档案，再查销售流水，
 *           这样即使药品已下架，历史报表仍能显示原分类。
 * 参数说明：name —— 药品名称
 * 返回值  ：分类字符串；都查不到时返回 "—"
 */
static const char *categoryOfName(const char *name)
{
    Drug *p = NULL;                         /* 药品遍历指针 */
    SaleRecord *r = NULL;                   /* 流水遍历指针 */

    for (p = g_drugHead; p != NULL; p = p->next) {
        if (strcmp(p->name, name) == 0) {
            return p->category;
        }
    }
    for (r = g_saleHead; r != NULL; r = r->next) {
        if (strcmp(r->drugName, name) == 0) {
            return r->category;
        }
    }
    return "—";
}

/**
 * 函数名称：reportDrugTop
 * 功能描述：按药品汇总销量并排行，输出前 N 名的销量、金额与贡献度，
 *           为采购与陈列提供参考。
 * 参数说明：out  —— 输出流
 *            topN —— 排行条数
 * 返回值  ：无
 */
static void reportDrugTop(FILE *out, int topN)
{
    SumItem *arr = NULL;                    /* 药品聚合数组 */
    int n = 0;                              /* 动销品种数 */
    int i;                                  /* 循环计数器 */
    double total = 0.0;                     /* 全部销售额 */

    n = aggSales(2, &arr);
    if (n == 0) {
        fprintf(out, "\n  【三、药品销量排行】暂无销售流水。\n");
        free(arr);
        return;
    }
    for (i = 0; i < n; i++) {
        total += arr[i].amount;
    }
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByQtyDesc);
    if (topN > n) topN = n;

    fprintf(out, "\n  【三、药品销量排行（前 %d 名）】\n  ", topN);
    fputCell(out, "名次", 6);
    fputCell(out, "药品名称", 20);
    fputCell(out, "功能分类", 14);
    fputCellRight(out, "销量", 8);
    fputCellRight(out, "销售金额(元)", 14);
    fputCellRight(out, "贡献度", 10);
    fprintf(out, "\n  ");
    for (i = 0; i < 72; i++) fputc('-', out);
    fprintf(out, "\n");

    for (i = 0; i < topN; i++) {
        char rankBuf[8];                    /* 名次文本 */
        char qtyBuf[16];                    /* 销量文本 */
        char amtBuf[24];                    /* 金额文本 */
        char pctBuf[16];                    /* 贡献度文本 */
        const char *cat = categoryOfName(arr[i].key);  /* 该药品的分类 */

        
        snprintf(rankBuf, sizeof(rankBuf), "%d", i + 1);
        snprintf(qtyBuf, sizeof(qtyBuf), "%d", arr[i].qty);
        snprintf(amtBuf, sizeof(amtBuf), "%.2f", arr[i].amount);
        snprintf(pctBuf, sizeof(pctBuf), "%.1f%%",
                 (total > 0.0) ? 100.0 * arr[i].amount / total : 0.0);

        fprintf(out, "  ");
        fputCell(out, rankBuf, 6);
        fputCell(out, arr[i].key, 20);
        fputCell(out, cat, 14);
        fputCellRight(out, qtyBuf, 8);
        fputCellRight(out, amtBuf, 14);
        fputCellRight(out, pctBuf, 10);
        fprintf(out, "\n");
    }
    fprintf(out, "  ");
    for (i = 0; i < 72; i++) fputc('-', out);
    fprintf(out, "\n");
    if (total > 0.0) {
        double top3 = 0.0;                  /* 前三名金额合计 */
        for (i = 0; i < topN && i < 3; i++) {
            top3 += arr[i].amount;
        }
        fprintf(out, "   前三名合计占全部销售额的 %.1f%%，是重点备货品种。\n",
                100.0 * top3 / total);
    }
    free(arr);
}

/**
 * 函数名称：reportMonth
 * 功能描述：按月份汇总销售趋势，输出每月笔数、销量、金额与环比增长率。
 * 参数说明：out —— 输出流
 * 返回值  ：无
 */
static void reportMonth(FILE *out)
{
    SumItem *arr = NULL;                    /* 月份聚合数组 */
    int n = 0;                              /* 月份个数 */
    int i;                                  /* 循环计数器 */
    double prev = 0.0;                      /* 上个月的销售额 */

    n = aggSales(3, &arr);
    if (n == 0) {
        fprintf(out, "\n  【四、月度销售趋势】暂无销售流水。\n");
        free(arr);
        return;
    }
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByKeyAsc);

    fprintf(out, "\n  【四、月度销售趋势】\n  ");
    fputCell(out, "月份", 10);
    fputCellRight(out, "销售笔数", 10);
    fputCellRight(out, "销售数量", 10);
    fputCellRight(out, "销售金额(元)", 14);
    fputCellRight(out, "环比增长", 12);
    fprintf(out, "\n  ");
    for (i = 0; i < 58; i++) fputc('-', out);
    fprintf(out, "\n");

    for (i = 0; i < n; i++) {
        char timesBuf[16];                  /* 笔数文本 */
        char qtyBuf[16];                    /* 数量文本 */
        char amtBuf[24];                    /* 金额文本 */
        char rateBuf[20];                   /* 环比文本 */

        snprintf(timesBuf, sizeof(timesBuf), "%d", arr[i].times);
        snprintf(qtyBuf, sizeof(qtyBuf), "%d", arr[i].qty);
        snprintf(amtBuf, sizeof(amtBuf), "%.2f", arr[i].amount);
        if (i == 0) {
            snprintf(rateBuf, sizeof(rateBuf), "%s", "--");
        } else if (prev > 0.005) {
            snprintf(rateBuf, sizeof(rateBuf), "%+.1f%%",
                     100.0 * (arr[i].amount - prev) / prev);
        } else {
            snprintf(rateBuf, sizeof(rateBuf), "%s", "新增");
        }
        fprintf(out, "  ");
        fputCell(out, arr[i].key, 10);
        fputCellRight(out, timesBuf, 10);
        fputCellRight(out, qtyBuf, 10);
        fputCellRight(out, amtBuf, 14);
        fputCellRight(out, rateBuf, 12);
        fprintf(out, "\n");
        prev = arr[i].amount;
    }
    fprintf(out, "  ");
    for (i = 0; i < 58; i++) fputc('-', out);
    fprintf(out, "\n");
    if (n >= 2) {
        fprintf(out, "   最近一个月销售额 %.2f 元，上一月 %.2f 元。\n",
                arr[n - 1].amount, arr[n - 2].amount);
    }
    free(arr);
}

/**
 * 函数名称：exportReport
 * 功能描述：把四张报表一次性写入文本文件 销售统计报表.txt，便于打印与归档。
 * 参数说明：无
 * 返回值  ：无
 */
static void exportReport(void)
{
    char path[MAX_PATHBUF];                 /* 报表文件全路径（ANSI） */
    char nameAnsi[64];                      /* 报表文件名（ANSI 编码，供 fopen 使用） */
    FILE *fp = NULL;                        /* 报表文件指针 */
    char timeBuf[MAX_DT];                   /* 导出时间 */

    utf8ToAnsi("销售统计报表.txt", nameAnsi, sizeof(nameAnsi));
    buildPath(path, sizeof(path), nameAnsi);
    fp = fopen(path, "w");
    if (fp == NULL) {
        setColor(C_ERR);
        printf("  无法创建报表文件：%s\n", path);
        setColor(C_DEF);
        return;
    }
    nowString(timeBuf, sizeof(timeBuf));
    fprintf(fp, "==================================================\n");
    fprintf(fp, "            药 房 销 售 统 计 报 表\n");
    fprintf(fp, "==================================================\n");
    fprintf(fp, "  生成时间：%s\n", timeBuf);
    fprintf(fp, "  数据来源：sales.txt（销售流水） / drugs.txt（药品档案）\n");

    reportSummary(fp);
    reportCategory(fp);
    reportDrugTop(fp, 10);
    reportMonth(fp);

    fprintf(fp, "\n  报表结束。\n");
    fclose(fp);
    setColor(C_OK);
    {
        char showBuf[MAX_PATHBUF * 2];      /* 供显示的 UTF-8 路径 */
        ansiToUtf8(path, showBuf, sizeof(showBuf));
        printf("  报表已导出到：%s\n", showBuf);
    }
    setColor(C_DEF);
}

/**
 * 函数名称：salesReport
 * 功能描述：销售统计子菜单的循环控制，提供总览、分类、排行、月度与导出功能。
 * 参数说明：无
 * 返回值  ：无
 */
static void salesReport(void)
{
    int choice;                             /* 子菜单选择 */

    for (;;) {
        clearScreen();
        printBanner("销售统计分析");
        printMenuLine("1. 销售总览（笔数 / 销量 / 金额 / 客单价）");
        printMenuLine("2. 按功能分类统计（销售额占比）");
        printMenuLine("3. 药品销量排行榜（前 10 名）");
        printMenuLine("4. 月度销售趋势（含环比增长）");
        printMenuLine("5. 导出完整报表到文件");
        printMenuLine("0. 返回主菜单");
        printf("\n");
        choice = askInt("  请选择 [0-5]：", 0, 5);
        if (g_quit || choice == 0) {
            return;
        }
        printf("\n");
        switch (choice) {
        case 1:
            reportSummary(stdout);
            break;
        case 2:
            reportCategory(stdout);
            break;
        case 3:
            reportDrugTop(stdout, 10);
            break;
        case 4:
            reportMonth(stdout);
            break;
        case 5:
            exportReport();
            break;
        default:
            break;
        }
        pauseScreen();
        if (g_quit) {
            return;
        }
    }
}

/*=============================== 数据维护 ===========================*/

/**
 * 函数名称：fileSizeOf
 * 功能描述：取得指定数据文件的字节数，用于数据维护界面显示。
 * 参数说明：fileName —— 文件名（不含目录）
 * 返回值  ：文件字节数，文件不存在返回 -1
 */
static long fileSizeOf(const char *fileName)
{
    char path[MAX_PATHBUF];                 /* 文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */
    long size = -1;                         /* 文件长度 */

    buildPath(path, sizeof(path), fileName);
    fp = fopen(path, "rb");
    if (fp == NULL) {
        return -1;
    }
    fseek(fp, 0L, SEEK_END);
    size = ftell(fp);
    fclose(fp);
    return size;
}

/**
 * 函数名称：dataMaintain
 * 功能描述：数据维护子菜单：查看数据文件、重新载入、清空流水、
 *           恢复演示数据、调整临期天数。
 * 参数说明：无
 * 返回值  ：无
 */
static void dataMaintain(void)
{
    int choice;                             /* 子菜单选择 */

    for (;;) {
        char pathBuf[MAX_PATHBUF];          /* 文件路径缓冲 */
        long sz;                            /* 文件长度 */

        clearScreen();
        printBanner("数据文件维护");
        printf("  数据目录：%s\n\n", g_dataDirShow);
        buildPath(pathBuf, sizeof(pathBuf), FILE_DRUG);
        sz = fileSizeOf(FILE_DRUG);
        printf("    %-16s %8ld 字节   %d 条记录\n", FILE_DRUG, sz, countDrugs());
        sz = fileSizeOf(FILE_SALE);
        {
            SaleRecord *r = NULL;           /* 流水遍历指针 */
            int cnt = 0;                    /* 流水条数 */
            for (r = g_saleHead; r != NULL; r = r->next) cnt++;
            printf("    %-16s %8ld 字节   %d 条记录\n", FILE_SALE, sz, cnt);
        }
        sz = fileSizeOf(FILE_CFG);
        printf("    %-16s %8ld 字节\n\n", FILE_CFG, sz);

        printMenuLine("1. 重新从文件载入数据（放弃未保存的修改）");
        printMenuLine("2. 清空全部销售流水");
        printMenuLine("3. 恢复为演示数据（覆盖现有档案）");
        printMenuLine("4. 修改临期预警天数");
        printMenuLine("5. 立即保存当前数据");
        printMenuLine("0. 返回主菜单");
        printf("\n");
        choice = askInt("  请选择 [0-5]：", 0, 5);
        if (g_quit || choice == 0) {
            return;
        }
        switch (choice) {
        case 1:
            freeDrugs();
            freeSales();
            if (loadDrugs() < 0) {
                setColor(C_WARN);
                printf("  药品档案读取失败，已恢复演示数据。\n");
                setColor(C_DEF);
                seedDemoData();
            }
            loadSales();
            loadConfig();
            setColor(C_OK);
            printf("  数据已重新载入，共 %d 种药品。\n", countDrugs());
            setColor(C_DEF);
            break;
        case 2: {
            int ok;                         /* 确认结果 */
            ok = askConfirm("  确认清空全部销售流水吗？（药品档案不受影响）");
            if (!g_quit && ok == 1) {
                freeSales();
                saveSales();
                setColor(C_OK);
                printf("  销售流水已清空。\n");
                setColor(C_DEF);
            }
            break;
        }
        case 3: {
            int ok;                         /* 确认结果 */
            ok = askConfirm("  确认用演示数据覆盖现有药品档案与流水吗？");
            if (!g_quit && ok == 1) {
                freeDrugs();
                freeSales();
                seedDemoData();
                saveDrugs();
                saveSales();
                setColor(C_OK);
                printf("  演示数据已恢复，共 %d 种药品。\n", countDrugs());
                setColor(C_DEF);
            }
            break;
        }
        case 4: {
            int days;                       /* 新的临期天数 */
            days = askInt("  请输入临期预警天数（30~365）：", 30, 365);
            if (!g_quit) {
                g_nearDays = days;
                saveConfig();
                setColor(C_OK);
                printf("  临期预警天数已设为 %d 天。\n", g_nearDays);
                setColor(C_DEF);
            }
            break;
        }
        case 5:
            saveDrugs();
            saveSales();
            saveConfig();
            setColor(C_OK);
            printf("  全部数据已保存。\n");
            setColor(C_DEF);
            break;
        default:
            break;
        }
        pauseScreen();
        if (g_quit) {
            return;
        }
    }
}

/*=============================== 主菜单与主函数 =====================*/

/**
 * 函数名称：showMainMenu
 * 功能描述：显示主菜单，并在顶部输出当前经营状况摘要。
 * 参数说明：无
 * 返回值  ：无
 */
static void showMainMenu(void)
{
    Drug *p = NULL;                         /* 药品遍历指针 */
    int lowCnt = 0;                         /* 库存不足品种数 */
    int expCnt = 0;                         /* 临期品种数 */
    char today[MAX_DATE + 2];               /* 当天日期 */
    char status[128];                       /* 状态栏文本 */

    for (p = g_drugHead; p != NULL; p = p->next) {
        char expBuf[MAX_DATE + 4];          /* 失效日期缓冲 */
        if (p->stock <= p->lowLimit) lowCnt++;
        expiryOf(p, expBuf, sizeof(expBuf));
        if (daysUntil(expBuf) <= g_nearDays) expCnt++;
    }
    todayString(today, sizeof(today));

    setColor(C_TITLE);
    printf("\n");
    hr('=', 74);
    putCenter("药 房 销 售 管 理 系 统", 74);
    printf("\n");
    hr('=', 74);
    setColor(C_DEF);
    printf("  日期：%s    药品品种：%d 种    库存总量：%d 件\n",
           today, countDrugs(), totalStock());
    printf("  库存预警：%d 种    临期提醒：%d 种    临期阈值：%d 天\n",
           lowCnt, expCnt, g_nearDays);
    hr('-', 74);
    snprintf(status, sizeof(status), " 当前共有 %d 种药品、%d 件库存",
             countDrugs(), totalStock());
    (void)status;

    setColor(C_MENU);
    printMenuLine("1. 新增药品入库");
    printMenuLine("2. 查询药品（名称 / 分类 / 编号 / 销量排行）");
    printMenuLine("3. 修改药品信息");
    printMenuLine("4. 删除药品记录");
    printMenuLine("5. 临期药品提醒");
    printMenuLine("6. 库存预警与补货建议");
    printMenuLine("7. 销售统计报表");
    printMenuLine("8. 模拟销售（收银）");
    printMenuLine("9. 排序浏览");
    printMenuLine("A. 数据文件维护");
    printMenuLine("0. 保存并退出系统");
    setColor(C_DEF);
    hr('-', 74);
}

/**
 * 函数名称：main
 * 功能描述：程序入口。初始化控制台与数据文件，载入药品档案、销售流水与系统参数，
 *           然后循环显示主菜单并分派各项功能，退出前统一保存数据。
 * 参数说明：无
 * 返回值  ：0 表示正常结束
 */
int main(void)
{
    int choice;                             /* 主菜单选择 */
    char ch;                                /* 菜单字符输入缓冲 */

    consoleInit();
    initDataDir();
    loadConfig();

    if (loadDrugs() < 0) {                  /* 首次运行：生成演示数据 */
        printf("\n  检测到尚无药品档案，正在生成演示数据……\n");
        seedDemoData();
        saveDrugs();
        saveSales();
        printf("  已生成 %d 种药品与近半年销售流水，按回车进入系统。\n",
               countDrugs());
        pauseScreen();
    }
    loadSales();

    for (;;) {
        clearScreen();
        showMainMenu();
        printf("  请输入功能编号：");
        if (scanf(" %c", &ch) != 1) {
            g_quit = 1;
        }
        while (getchar() != '\n' && !feof(stdin)) {
            /* 清掉本行剩余字符，避免影响下一次输入 */
        }
        if (g_quit) {
            break;
        }
        if (ch == 'a' || ch == 'A') {
            dataMaintain();
            continue;
        }
        if (!isdigit((unsigned char)ch)) {
            setColor(C_ERR);
            printf("  无效的菜单编号，请重新选择。\n");
            setColor(C_DEF);
            pauseScreen();
            continue;
        }
        choice = ch - '0';
        if (choice == 0) {
            break;
        }
        switch (choice) {
        case 1:
            addDrug();
            pauseScreen();
            break;
        case 2:
            queryDrug();
            break;
        case 3:
            modifyDrug();
            pauseScreen();
            break;
        case 4:
            deleteDrug();
            pauseScreen();
            break;
        case 5:
            nearExpiryReport();
            pauseScreen();
            break;
        case 6:
            stockReport();
            pauseScreen();
            break;
        case 7:
            salesReport();
            break;
        case 8:
            sellDrug();
            pauseScreen();
            break;
        case 9:
            sortBrowse();
            break;
        default:
            setColor(C_ERR);
            printf("  无效的菜单编号，请重新选择。\n");
            setColor(C_DEF);
            pauseScreen();
            break;
        }
        if (g_quit) {
            break;
        }
    }

    saveDrugs();
    saveSales();
    saveConfig();
    printf("\n");
    setColor(C_OK);
    printf("  数据已保存，感谢使用药房销售管理系统，再见！\n");
    setColor(C_DEF);
    return 0;
}
